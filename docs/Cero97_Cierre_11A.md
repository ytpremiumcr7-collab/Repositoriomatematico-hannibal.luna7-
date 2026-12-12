# Cero 97M · validación del mecanismo §11-A y piloto técnico

## Bloque, entradas y regla

Intervención sobre la cabeza 0 de la capa de índice 5, en el Transformer de
97,241,856 parámetros **inicializado**, no en un checkpoint preentrenado.
Usa en el piloto los IDs BPE 16k preparados del ZIP de Cero. No se publica el
ZIP, tokenizador, corpus, activaciones ni pesos. PCA se ajusta con valores
de 1,024 tokens de entrenamiento por semilla y queda congelado; K=4 y tau=1.

```text
z_ij = dot(Q_i,K_j)/sqrt(d_head)
x_ij = z_ij - max(z_i en las claves válidas)
H_j  = Shannon(softmax((V_j - media_PCA) @ base_PCA))
P_ij = softmax_sobre_claves_validas(x_ij - lambda * H_j)
Y_i  = sum_j P_ij * V_j
```

Centrar antes de restar la penalización evita un falso cero por redondeo de
logits grandes; el softmax puede recentrar después. Las claves futuras quedan
con peso cero. El flujo principal usa la misma ruta explícita para la cabeza
seleccionada en los tres brazos, incluso en el cero; se verifica primero paridad
con SDPA nativo. Ello evita confundir arquitectura con el orden de operaciones.
No se midieron núcleos CUDA ni se afirma compatibilidad de rendimiento en GPU.

## Qué queda fijo · Control pareado

- **Cero, entropía, gaussiano.** Inicialización, lotes, ventanas de validación,
  número de tokens, AdamW y misma regla warmup + coseno en los tres brazos.
  LR y piso vienen de la config, pero el horizonte y warmup se adaptan al
  piloto: no es una réplica del entrenamiento de producción de 120,000 pasos.
- **Control de magnitud.** Una normal independiente por clave, con desviación
  estándar estimada **solo en la calibración de train al inicio**. Se fija
  la escala por semilla. No se baraja la entropía de todo el ejemplo, ni se
  normaliza por la secuencia completa: eso puede llevar información futura al
  prefijo. En caché, una clave conserva su misma realización. Varianza
  coincidente en la ley de calibración no equivale a una distribución idéntica
  ni a varianza idéntica en cada prefijo o durante todo el entrenamiento.
- El gradiente por V de H sigue activo para entropía; el ruido no lo tiene.
  Si aparece una ventaja confirmada, un cuarto brazo opcional,
  `--detached`, preserva idéntico sesgo de inferencia y corta solo esa rama de
  gradiente. Sirve para distinguir estructura del sesgo y camino de gradiente.
- Validación fija, no solapada, con idénticos tokens por brazo y semilla.
  La perplejidad sale de la NLL media, no del promedio de perplejidades por
  ventana. Guardar curvas, norma de gradiente y segundos por actualización.
  Validación aquí no equivale a un test reservado de generalización.

## Caso límite y qué demostrar

```latex
D=\max_{j\in S} H_j-\min_{j\in S}H_j,\qquad
R=\sum_{j\in S}(P_{0j}-P_{\lambda j})H_j,\qquad V_0=\operatorname{Var}_{P_0}(H).
```

Si lambda ≥ 0 y D>0:

```latex
V_0\frac{1-e^{-\lambda D}}{D}\le R\le V_0\frac{e^{\lambda D}-1}{D},
\qquad \operatorname{TV}(P_\lambda,P_0)\le\tanh(\lambda D/4).
```

La variación total es la mitad de la norma L1 por fila (no el porcentaje L2 del
barrido original). La razón de probabilidades en el soporte está entre
e^{-tD} y e^{tD}; esos factores también acotan la varianza porque es el mínimo
de la media del error cuadrático sobre centros. Integrar la derivada −Var(H)
de la lectura de H da la primera cota. Para la segunda, sea [a,b] el rango
de P_lambda/P_0, de media 1 bajo P_0. La secante de la parte positiva acota TV
por (b−1)(1−a)/(b−a). Para b/a=c, AM–GM acota esto por
(√c−1)/(√c+1), con c=e^{λD}. Con D=0, ambas variaciones son nulas. Una fila
con una clave válida no cambia. Incluso con TV positiva, el vector Y puede
quedarse intacto por cancelación. Los flujos positivo y negativo de ΔP tienen
masa TV, de modo que la norma de ΔY no supera TV por el diámetro de los valores.
La divergencia KL en ambos sentidos, sumada, vale exactamente λR.

### Decisión antes de abrir variantes

```text
NLL_entropia - NLL_Cero < ln(0.995)  AND  NLL_entropia - NLL_gaussiano < 0
```

Éste es el corte puntual previo, equivalente a una mejora relativa de PPL
superior a 0.5% frente a Cero y estricta frente al aleatorio. No es un test
estadístico; tres semillas, pocas actualizaciones y una validación fija son un
piloto. Para afirmar mejora generalizable se necesitan varias semillas,
presupuesto mayor, intervalo pareado apropiado y test retenido. No elegir
semillas, ventanas, lambda ni dirección después de mirar los resultados.

- **A, lambda aprendible:** no queda cerrada con ver un valor no nulo. La derivada
  de la salida respecto de lambda es la covarianza negativa entre H y V. La
  señal puede anularse, y valores negativos invierten la preferencia.
- **B, varias cabezas:** no hay escalamiento lineal garantizado. La proyección
  de salida puede cancelar cambios opuestos y las capas posteriores son no
  lineales. Medir de forma separada, no asumir un factor m.
- **C, temperatura por fila:** usar B1 de una pasada para un primer control, si se
  retoma. Con logits fijos, subir la temperatura sube la entropía salvo logits
  constantes. Un coeficiente positivo no garantiza autorregulación: la
  realimentación implícita B2 puede tener múltiples ramas.
- **D, realimentación propuesta:** para q_j fijo, normalizar la columna
  `sum_i P_ij q_j` devuelve exactamente q_j si su masa es positiva. Sin
  normalizar, no es una distribución; emplear consultas futuras, además, puede
  romper causalidad. No implementar esa fórmula como si fuera un nuevo efecto.
  Fallar en converger tampoco demuestra que no exista punto fijo.

## Ejecutar con el ZIP ya disponible

Desde el directorio raíz de Cero descomprimido, con PyTorch y NumPy instalados.
Copiar `integrations/cero97/paired.py` desde este repositorio a
`experiments/pair_entropy/paired.py`, junto al `run.py` original.

```sh
python -m experiments.pair_entropy.paired \
  --data experiments/pair_entropy/oasst_bpe16k \
  --out resultados/triada30 --steps 30 --seq 128 \
  --eval-windows 32 --seeds 42 43 44 --batch-schedule legacy-shift --device cpu
```

Para la campaña pesada local: usar un directorio de salida nuevo, `--steps
1000 --device cuda --checkpoint-every 100`. CPU FP32 fue la referencia;
CUDA debe pasar su control local antes de iniciar la campaña pesada. Reanudar
con el mismo comando y `--resume`; el horizonte no cambia. Los checkpoints se
guardan en el equipo que corre y contienen pesos y optimizador, nunca se suben
al repo. Puede usarse `--max-steps-this-run` para pausar dentro de un brazo
siempre que se guarden checkpoints. No cambiar corpus, configuración,
hardware/backend ni ambiente si se quiere comparar exactamente. Prever espacio
de disco de varios GiB si se conservan todos los estados.

```sh
python -B examples/cero_entropy_mechanism.py
```

El control autónomo prueba las cotas fila a fila, divergencia simétrica, máscara,
cancelación y el caso de redondeo en binary64. Las demostraciones anteriores son
analíticas y los controles ejecutables no agregan un teorema Lean nuevo.

El signo del control C se obtiene directamente diferenciando logsumexp y la
media de los logits: a T positivo, `dH/dT = Var_P(z)/T^3`, estrictamente
positivo si los logits no son todos iguales. Para B, dos cabezas con cambios
d y −d y proyección de salida que las sume bastan como contraejemplo.

El comando anterior reproduce el muestreo del piloto: las semillas contiguas
comparten varios lotes desplazados en una posición (`seed + 1000 + paso`).
Eso conserva el contraste **dentro** de cada semilla, pero el piloto se
resume con diferencias y rangos, no con un intervalo que trate los tres
calendarios de lotes como independientes. Para la campaña nueva quitar
`--batch-schedule legacy-shift`: el valor por defecto separa semilla,
fase y paso del generador, manteniendo los lotes idénticos entre brazos de
la misma semilla. Se conserva la opción histórica para reproducción.

## Verificación ejecutada

- ZIP original de 97M: 3 pruebas unitarias de atención y un barrido CPU FP32
  hasta 1,024 tokens. En las cuatro secuencias BPE de 128 tokens, el cambio
  relativo de logits a lambda=0 fue 4.02e-7. Con lambda=0.5 cambiaron 508/508
  filas elegibles; el cambio relativo L2 fue 3.0854% en pesos, 0.6551% en
  salida de cabeza y 0.0914% en logits. El error relativo máximo frente a
  KV cache fue 8.89e-7. Esto reproduce el mecanismo, no una mejora de NLL.
- Candidato de continuidad local: prueba corta en CPU con el modelo completo,
  pausa tras la primera actualización del brazo cero y recuperación de pesos
  y optimizador. Los tres brazos coincidieron con la réplica continua en
  pérdidas, normas de gradiente y validación. También se ejecutó una tríada
  de una actualización con el muestreo nuevo, separado por semilla.
- 1,920 filas sintéticas en las envolventes, más controles de nulidad, posición
  causal y precisión. Estos controles detienen un falso positivo antes de
  pasar a un experimento largo.

El resumen compacto de una campaña completa se puede reconstruir con:

```sh
python integrations/cero97/summarize.py /ruta/a/resultados/triada30
```


## Resultado: 30 pasos × 3 brazos × 3 semillas

Cero 97M, CPU FP32, PyTorch 2.10.0, escala lambda=0.5. Por cada brazo y semilla:
3,840 posiciones de entrenamiento y 4,096 de validación fija. Pérdida final
en nats/token (menor es mejor):

| Semilla | Cero | Entropía | Gaussiano | Entropía pasa el corte |
| --- | ---: | ---: | ---: | --- |
| 42 | 7.824854 | 7.828513 | 7.940925 | No |
| 43 | 7.822295 | 7.930970 | 7.877753 | No |
| 44 | 7.777931 | 7.777986 | 7.777818 | No |

La PPL geométrica sobre semillas de entropía fue +3.82% frente a Cero y
-1.95% frente al gaussiano; el efecto frente a gaussiano cambió de signo
según la semilla. **Ninguna semilla pasó los dos cortes.** Este piloto
no confirma la mejora de entrenamiento original. Tampoco estima el efecto de
otro lambda, otro corpus o un preentrenamiento largo. No se abrieron las
cuatro variantes ni se eligió otra configuración después de ver el resultado.
Separar conclusión de aprendizaje del éxito reproducido del mecanismo.

[Resumen agregado de las nueve corridas](../benchmarks/cero97_triads30.json).
Los tiempos son descriptivos de una máquina compartida, no un benchmark
dedicado de kernels. No se publica el ZIP ni datos fila a fila.

**Estado corregido.** El mecanismo está validado sobre Cero 97M inicializado
al azar. El piloto verificó que el código entrena y midió el comportamiento de
30 actualizaciones, no un preentrenamiento lingüístico ni el efecto de la pieza
durante uno. No se evaluó capacidad de generar español coherente. La condición
de avance de este piloto no es un veredicto de aprendizaje. Véase
[los requisitos de Fase 1](Cero97_Fase1.md).
