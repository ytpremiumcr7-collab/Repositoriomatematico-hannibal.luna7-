# Cero 97M · Fase 1 de preentrenamiento

**Estado:** mecanismo §11-A validado desde inicialización, optimizador probado
en un piloto técnico. **Preentrenamiento lingüístico no iniciado ni evaluado**.
La capacidad de generar español coherente sigue sin probarse. No interpretar
los 30 pasos como un resultado contra el preentrenamiento.

## Condiciones verificadas

- No hay una GPU CUDA visible en el entorno que ejecutó la comprobación
  (`nvidia-smi` no disponible, PyTorch 2.10 CPU, CUDA no disponible).
- En Drive se localizaron las ocho carpetas de restauración de los bloques
  01–08. El listado de cada una mostró la nota RESTAURAR y no las piezas ZIP.
  No se consideraron copias completas ni se contó su contenido en tokens.
  La [API de la fuente original](https://huggingface.co/api/datasets/epfml/FineWeb2-HQ-Plus/tree/146690ef88e86e6d728a03ea6f6d85037d8cf9fa/spa_Latn?limit=20)
  sí lista los ocho Parquet correspondientes (5,798,387,843 bytes comprimidos
  en conjunto). Verificar procedencia y licencia antes de procesar, conservar
  la revisión y no reemplazarlo en silencio por FineWeb2-HQ sin Plus.
- El importador `nativo.datos base` hace deduplicación exacta y separa train/valid.
  Por sí solo **no** reserva test ni deduplica cuasi duplicados. Debe partirse
  por grupos de duplicados y fijar 90/5/5 **antes** de ajustar el tokenizer,
  conservando un test intocado. Evitar cargar todo el dataset a RAM: iterar
  Parquet por lotes, procesar a disco y medir espacio de temporales. Verificar
  1.5B **tokens de train después de esas exclusiones**, no inferirlos de GB.
  OASST queda fuera del corpus de esta fase.

## Comprobar antes de un entrenamiento costoso

Copiar `phase1_preflight.py` y `paired.py` desde `integrations/cero97/` a
`experiments/pair_entropy/` del proyecto Cero. Ejecutar desde la raíz del
proyecto, con PyTorch CUDA en la máquina GPU:

```sh
nvidia-smi
python -m experiments.pair_entropy.phase1_preflight \
  --data datos_fineweb_es --gate-only --context 1024 --micro 8 --accum 4
python -m experiments.pair_entropy.phase1_preflight \
  --data datos_fineweb_es --context 1024 --micro 8 --accum 4 --updates 5
```

La primera comprobación falla si no hay CUDA o si faltan datos, espacio o
alineación declarada de bytes. No audita por sí sola la deduplicación o el
origen; el responsable del dataset verifica esos controles. La segunda
ejecuta **solo una prueba corta**, no una campaña: mide las tres rutas, en
BF16 nativo si está disponible o FP16 con escalado, con objetivos desplazados
un token y acumulación. No usar el tiempo medido con un solo lote como
presupuesto firme: medir luego todo el recorrido en varios cientos de
actualizaciones, incluyendo lectura, evaluación y escritura de checkpoints.
Probar paridad de reanudación y elegir un microlote que quepa en los tres brazos.
El modelo se crea con `LM(Config(...))`; no hay una clase `Cero97M` en el ZIP.

## Contrato del entrenador largo y métrica

No usar el runner del piloto para 1B de tokens. Reescribe el historial completo
en cada paso; por defecto 1,000 pasos son 128,000 objetivos por brazo, no 1B.
El entrenador largo debe escribir registros append-only y guardar cursor del
lote, optimizador, scheduler y estado de precisión en checkpoints atómicos.
Antes de la campaña comprobar reanudación en esa GPU con los tres brazos.
Mismo scheduler, precisión, máscaras y orden de lote en los **tres** brazos;
no variar workers entre comparadores. Referencia de [precisión mixta de
PyTorch](https://docs.pytorch.org/docs/stable/notes/amp_examples.html).

```text
presupuesto_por_brazo = 1,000,000,000 objetivos
8 * 1024 * 4 = 32,768 objetivos/actualización
30,517 actualizaciones completas + 18,944 objetivos en la última
1B por cada uno de tres brazos = 3B por semilla; 9B si se usan tres semillas
horas ≈ suma_brazos (objetivos_brazo / tasa_real_brazo) / 3600
```

Usar un último lote enmascarado para exactamente 1B, o predeclarar el
presupuesto común redondeado. Aplicar el scheduler por actualización real.
AdamW incluye decaimiento desacoplado además del término adaptativo.
Guía de [Chinchilla](https://arxiv.org/abs/2203.15556): 20×97,241,856≈1.94B
es una heurística de planificación, no un mínimo para aprender ni garantía
de competencia lingüística con este modelo y corpus.

```text
BPB = NLL_sum_nats / (ln(2) * bytes_UTF8_realmente_evaluados)
NLL_sum_nats = suma de las pérdidas de los tokens objetivo válidos
gate puntual = BPB(entropía) < BPB(Cero)-0.05 y BPB(entropía) < BPB(ruido)
```

Excluir BOS/EOS si no representan bytes de texto, y contar por igual solo
los objetivos cuyo texto UTF-8 realmente se evaluó. No dividir la NLL
promedio por el tamaño del corpus ni contar dos veces bytes solapados.
Con tokenización reversible y ventanas fijas, validar por documento el
mapa de bytes y compararlo con un bigrama en **el mismo** texto evaluado.
El preflight espera `bpb_manifest.json` con
`scoring_unit: "utf8_bytes_excluding_special_tokens"` y `valid`/`test` con
`scored_bytes` y `scored_targets` enteros positivos; la declaración no
sustituye la comprobación de alineación. Al entrenar, las decisiones se
toman con validación; el test queda para la evaluación final.

Que una sola ejecución no pase el umbral de utilidad no prueba que el
mecanismo nunca ayude, ni que el modelo no pueda aprender con otro presupuesto.
Salir del piloto exige medición comparativa real, además de evaluar
generación. No abrir variantes ni girar hasta completar esa etapa.
