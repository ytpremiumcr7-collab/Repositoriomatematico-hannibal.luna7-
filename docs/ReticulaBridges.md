# Puentes de la retícula comprobados en Lean

- **▲1.** Para matrices complejas de dimensión finita no nula, la traza
  descarta `AB − BA = cI` para cualquier `c ≠ 0`. El enunciado no se traslada
  directamente a operadores no acotados de dimensión infinita.
- **▲9.** La entropía de Shannon (logaritmo natural) de una distribución
  uniforme finita es `ln W`. Multiplicar por `k_B` recupera la expresión de
  Boltzmann en el caso equiprobable; no es una afirmación termodinámica general.
- **▲19.** En un conjunto finito no vacío, con `t = k_B T > 0`, la energía
  libre de cualquier distribución se descompone exactamente como
  `−t log Z + t KL(p‖g)`. La igualdad con el mínimo ocurre si y solo si
  `p = g`. Las probabilidades nulas de la distribución candidata están
  permitidas; Gibbs es estrictamente positiva.
- **▲28.** El sesgo `−λH_j` equivale a una coordenada extra en consulta y clave:
  `(Q, −λs)` y `(K_j, H_j)`, conservando la escala original `s ≠ 0`.
  La equivalencia se prueba para la máscara estricta de esta biblioteca y
  para cualquier lectura vectorial ponderada, incluso en filas vacías.
  El módulo previo `AttentionReadoutCovariance` comprueba por separado
  la derivada diagnóstica y la monotonía estricta cuando hay variación.
- **▲29.** En representación por pesos espectrales, el promedio es al menos
  el autovalor mínimo, con igualdad si y solo si todo peso positivo cae
  en el nivel mínimo. No se postula convergencia de un optimizador ni
  exactitud para un ansatz concreto.

Las demás filas de la retícula no se certifican aquí. Sobre todo, una
yuxtaposición de fórmulas no define por sí misma un acople ni un teorema.
Pruebas por la interfaz pública: `lake env lean tests/ReticulaBridges.lean`.
