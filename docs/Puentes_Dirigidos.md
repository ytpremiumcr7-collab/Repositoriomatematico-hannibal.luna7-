# Tres giros dirigidos: qué se transfiere y qué no

No se abrió una rotación geométrica ni se asignó significado a nuevos huecos. Se evaluaron tres conexiones con modelos de prueba explícitos.

## Antes del giro: conteos de grupos monocromáticos

Si se eligen tamaño y signo con el mismo peso en ambas direcciones y después un grupo uniforme de la lista elegible, el cociente es **conteo directo dividido por conteo inverso**. El primer cociente del borrador estaba escrito al revés; la ecuación de aceptación usaba el sentido correcto. Un conjunto vacío produce un paso nulo, no un intento repetido de elegir tamaño o signo.

```text
a = cantidad elegible en s, para (k,sigma)
b = cantidad elegible en s', para (k,-sigma)
q_forward = c/a
q_reverse = c/b
q_reverse/q_forward = a/b
alpha = min(1, (a/b)*exp(-beta*(E(s')-E(s))))
```

Se exportaron los conteos de los 16 estados para tamaños 1–4 y ambos signos, y el conteo directo/inverso de cada oferta elegible. Se preserva elegibilidad, pero no igualdad de cardinalidades: 96 de las 114 ofertas dirigidas tienen conteos diferentes. El [módulo previo de Lean](../MathAudit/MonochromaticProposal.lean) ya prueba el flujo por conteos. El piloto de campo no necesita una simetría falsa: se enumeraron 12 núcleos de plaqueta con campo ±0.25, dos temperaturas y topes 1, 2 y 4. El error de estacionariedad del núcleo corregido fue como máximo 1.2 × 10⁻¹⁶. Es una verificación de estacionariedad, no un benchmark de aceleración con campo.

[Conteos](../results/bridge_mono_pools.csv) · [Ofertas y cocientes](../results/bridge_mono_edges.csv) · [Campo](../results/bridge_mono_field_plaquette.csv).

## Giro 1 · Gram ↔ Wolff: dos espacios de estados diferentes

**Cadena en índices de atención.** Para una matriz simétrica de puntuaciones, las masas originales de fila hacen reversible la cadena; no garantizan rapidez. En el control de masas iguales, la meta es uniforme y MH con redibujado uniforme (incluido el índice actual) es i.i.d. En la familia de Grams de rango uno formada por vectores con signos opuestos, la autocorrelación integrada del signo del bloque es \(\exp(2a)/2\), donde \(a\) es el valor positivo de la puntuación. El baseline vale 0.5. La fórmula vale para dos estados por la razón \(P_{00}/(2P_{01})\), calculada en Lean, (el signo es un autovector con valor propio \(1-2P_{01}\), y se suma la serie geométrica de autocorrelaciones) y para los dos bloques balanceados por reducción a sus dos etiquetas; verificamos 4, 16 y 64 índices. En \(a=4\), el cociente es aproximadamente **2981**: un Gram simétrico puede mezclar mucho peor, incluso con bloques exactos.

**Wolff sobre espines con acoplamientos de Gram.** Aquí se añadió un modelo explícito: hay un espín por vértice y los acoplamientos fuera de diagonal son entradas no negativas de un Gram construido adrede. Un Gram semidefinido positivo no implica que sus entradas sean no negativas. Se enumeraron los 64 estados de seis vértices y todas las activaciones compatibles de enlaces para cada semilla, con dos acoplamientos entre bloques y tres β, a campo externo cero. Contra el flip local de un sitio, Wolff redujo la autocorrelación integrada de energía por **propuesta** en los seis casos (razón 0.030–0.413). Eso no es tiempo de ejecución, escalabilidad ni un muestreador de filas de atención. Las dos pruebas juntas muestran qué se transfiere: una interfaz de balance; no un algoritmo de clúster a cualquier Gram.

[Cadena de índices](../results/bridge_gram_rows.csv) · [Ising con acoplamientos de Gram](../results/bridge_gram_wolff.csv).

## Giro 2 · Diagnóstico ↔ Gram

Se fijaron los mismos datos \(X=I_4\), el mismo Gram \(G=I_4\), un PCA fijo de cuatro canales ajustado solo sobre el pequeño control de entrenamiento sintético y el mismo coeficiente 0.1. Se varió **solo** la proyección de valores: todas las claves iguales, o una proyección diagonal con escalas diferentes.

- Con valores iguales, todas las entropías de canal fueron \(\log 4\) y el diagnóstico no cambió, aunque las filas de \(G\) son distintas.
- Con proyección diagonal y todas las claves válidas, para la primera consulta la lectura de entropía pasó de **0.901805 a 0.885672**. Con una sola clave válida no cambió en ninguna fila.

Esto refuta que un Gram con filas distintas deba producir entropías distintas. La garantía de Lean detecta diferencias de entropía **en el soporte**, que dependen de los valores, no de la simetría del Gram. No se usaron activaciones de un transformer real.

[Control diagnóstico](../results/bridge_gram_diagnostic.csv).

## Giro 3 · Bisección B2 aplicada a una fila de Gram

Los logits \((0,1)\) del ejemplo certificado son la segunda fila de \(I_2\). Con \(T_0=70\) y coeficiente −100, el extremo inferior es positivo y hay una única raíz. Desde \(T_0\), la iteración directa alterna entre intervalos disjuntos. La bisección sobre \(T-f(T)\) retiene la raíz y divide el ancho por dos a cada paso; Lean verifica ambos invariantes para mapas no crecientes en temperaturas positivas.

Con comparaciones de signo hechas por enclosures racionales de log y exp, 36 pasos dan \(\hat T\approx 2.5587099379\) y un error certificado **menor que \(5.05\times10^{-10}\)**. A ese mismo paso, la iteración directa permanece a más de 16.44 de la raíz. Las salidas CSV se imprimen en coma flotante, pero la decisión de cada lado y la cota se fijan antes con racionales exactos. Otro problema solo puede reutilizar el método si tiene dominio, residual, cambio de signo y condiciones de unicidad adecuados.

[Brackets y comparación de error](../results/bridge_b2_bisection.csv).

## Estado

El giro de bisección se puede usar ya bajo sus hipótesis. El diagnóstico es una comprobación del alineamiento elegido y requiere datos reales para evaluar utilidad. El puente de balance Gram–Wolff está vigente; la aceleración de una cadena de **índices** no se hereda y el resultado de seis espines no es un benchmark de atención. Para ampliar esa parte habría que fijar explícitamente estado, objetivo, transición y costo, no abrir vecinos sin interfaz.

```sh
python -B examples/directed_bridges.py --out results
lake env lean -DwarningAsError=true tests/DirectedBridges.lean
```
