# Auditoría integral del repositorio matemático

## Qué se revisó

Se contrastó el inventario de main, la hipótesis fuente, las ecuaciones, los 15 apartados del mapa, los módulos públicos, todas las suites y todos los ejemplos/resultados numéricos. La hipótesis original permanece intacta: un caso de prueba o una identidad algebraica no certifica la aplicación entera.

La puerta de verificación [audit_repository.py](../scripts/audit_repository.py) comprueba que todos los módulos tengan su importación pública, compila cada módulo y suite con advertencias como errores, inspecciona los axiomas de todos los teoremas públicos declarados por la biblioteca y rechaza sorryAx o axiomas propios. Los únicos axiomas admitidos son propext, Classical.choice y Quot.sound. También compila los tres programas C++ con advertencias estrictas, ejecuta los diez puntos de entrada Python y compara todos los CSV publicados, excluyendo el reloj y métricas que lo usan. No exige reproducir el tiempo del hardware.

Inventario auditado: **29 módulos, 270 teoremas públicos, 18 suites, 24 CSV y 505 corridas por semilla**. Los CSV incluyen también enumeraciones y agregados; esos no se cuentan como corridas nuevas. Se validaron 164 enlaces relativos a archivos de documentación y código. En esta reproducción se usaron Lean 4.36.0, Mathlib v4.36.0, NumPy 2.3.5 y g++ 14.2.0. La hipótesis original no se editó.

## Dónde era posible afirmar más

| Sección | Antes | Resultado más fuerte y alcance |
| --- | --- | --- |
| §2 · Ley discreta | Distinción conceptual, sin bloque reutilizable. | [Sumar masas por fibra](../MathAudit/DiscretePushforward.lean) preserva no negatividad y normalización y compone exactamente. En un juguete finito, plegar tres masas iguales a dos clases da 2/3 a una clase, no 1/2. Esto no fija la ley de ruido del modelo ni demuestra seguridad. |
| §5 · Momentos Adam | Corrección exacta con entrada constante. | [Fórmula completa](../MathAudit/MomentAndGame.lean) con secuencia e inicio arbitrarios. La masa de los pesos de las observaciones es exactamente $1-\beta^t$; esa es la razón del denominador cuando no es cero. No demuestra convergencia de Adam. |
| §7 · Clifford | Repetir la gamma temporal no daba una cuarta matriz. | [Obstrucción para toda matriz](../MathAudit/CliffordObstruction.lean): en la representación 2×2 explícita, la única matriz que anticonmuta con las tres gammas es la cero. Por tanto ninguna cuarta espacial puede tener cuadrado $-I$. No se cambia la arquitectura de la GNN. |
| §8 · Gram y equilibrio | Simetría caracterizada por masas iguales. | Con puntuaciones simétricas finitas, [el uniforme es estacionario si y solo si las masas son iguales, si y solo si las filas normalizadas son simétricas](../MathAudit/UniformStationary.lean). El nuevo sentido usa pesos estrictamente positivos; no se extiende automáticamente a una máscara desconectada. |
| §10 · Juego mixto | Cota y criterio para que una mezcla de filas llegue a la fila uniforme. | [Minimización exacta de columnas](../MathAudit/MomentAndGame.lean): para cualquier fila de pagos fija, una columna pura minimizadora ya alcanza el mínimo sobre todas las mezclas. No es un teorema de velocidad de actualización ni sustituye la optimización de la mezcla de filas. |
| §15 · Umbrales | 32 de 50 con hipótesis nula exactamente 1/2. | [Corte exacto para nulos racionales](../MathAudit/RationalBinomial.lean) y prueba de minimalidad: 35/50 para 9/16, 33/50 para 9/17 y 32/50 para 1665/3329, a nivel unilateral del 5 %. Solo para 50 Bernoulli independientes con ese nulo; no para coordenadas dependientes. |

Los umbrales muestran un encaje entre §1 y §15: la probabilidad exacta por coordenada sí puede cambiar la regla de decisión. El conteo marginal no prueba independencia.

## Revisión de los demás bloques y límites

| Bloque | Estado y prueba que realmente faltaría |
| --- | --- |
| §1 | Conteos y probabilidades exactas para centro arbitrario y radios enteros y reales. Falta una hipótesis de dependencia para usar un test sobre muchas observaciones. |
| §3 | La condición ortogonal exacta del mínimo y la geometría modular/real ya son generales. Ninguna desigualdad euclidiana prueba recuperación discreta ni rendimiento. |
| §4 | La recurrencia y el límite de la varianza valen en el caso libre bajo las hipótesis de covarianza escritas. Para el sistema con gradiente falta definir la ley de su ruido y la dependencia temporal. |
| §6 | Reindexación conjunta de pesos, valores y máscaras; no equivariancia general de un sesgo posicional fijo. Falta un descriptor concreto para validar un modelo, no otra prueba de reindexación. |
| §9 | La nulidad por fila ya es un iff exacto. Hacen falta estimadores concretos y unidades para dar un significado físico o empírico a los descriptores. |
| §11-A/B/C | Soporte estricto, cambio de salida, covarianza, bisección y estacionariedad en logits ya están separados. El PCA solo tiene controles sintéticos; hacen falta activaciones, capa/cabeza y tarea para medir utilidad. B2 no promete convergencia de toda dinámica. |
| §12 | Conmutación y preservación algebraica en conjugación están verificadas; no se ha identificado un operador de aplicación ni formalizado toda su evolución diferencial. |
| §13 | Estabilidad algebraica en los reales exactos y pruebas representativas de magnitud 1000, no una certificación del redondeo en todo formato de coma flotante. |
| §14 | Se conservan las condiciones físicas en la referencia; no se convierte una analogía de red en ley física. |
| ▲AI / puentes | Corrección de Hastings y casos de reversibilidad probados. Se mantienen separados los controles geométricos negativos, Wolff sin campo, el corrector con campo y la cadena en índices de Gram. Los resultados de Ising no afirman aceleración de atención. |

Para avanzar, el dato más valioso sería un **checkpoint con activaciones reales** para §11-A. La siguiente prueba matemática reutilizable sería la estabilidad en un formato de coma flotante fijado para §13 o la estacionariedad bajo máscaras conexas en §8. No hay que abrir una rotación general para ninguna.

```sh
python -B scripts/audit_repository.py --full
# Para repetir solo una campaña numérica:
python -B scripts/audit_repository.py --only examples --full --reports lego_exhaustive
```
