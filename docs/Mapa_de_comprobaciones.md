# Piezas y cobertura de la biblioteca Lean

La [hoja de ecuaciones](Ecuaciones_Corregidas.md) no es una certificación de todos los modelos. Este índice distingue los enunciados que están en el código de las decisiones pendientes y de los resultados experimentales.

## Cómo encajan las piezas

- **§1: simetría por traslación.** La biyección modular reduce cualquier centro a cero. El conteo entero se reutiliza al pasar a un radio real: basta tomar el piso, salvo radios negativos.
- **§11 → §9 y §13: igualdad de softmax.** Dos vectores de logits producen la misma distribución exactamente cuando difieren por una constante común. En §9, para una fila $z$ y una penalización $a\,b_j$, esto da la condición exacta:
  $$
  \operatorname{softmax}(z-a b)=\operatorname{softmax}(z)
  \quad\Longleftrightarrow\quad a=0\ \text{o}\ b\text{ es constante}.
  $$
  Para todas las filas, se anula el efecto si todos los coeficientes por fila son cero o si el vector de claves es constante. El rango de la matriz de penalización es a lo sumo uno; no hace falta que la matriz sea cero para que su efecto se cancele.
- **§13: centrado estable.** Con logits reales finitos y un máximo $m$, cada exponencial desplazada está en $(0,1]$; la suma está en $[1,n]$, incluso con máximos empatados. La distribución no cambia en aritmética exacta. Esto no certifica un formato particular de coma flotante.
- **§6: reindexación conjunta.** Si se reordenan de forma coherente puntuaciones y valores, el promedio ponderado de una consulta no cambia; reordenar también las consultas reordena las salidas. Se verifica por separado el fallo de un sesgo fijo por posición: con tres posiciones, contenido nulo y el intercambio de las dos primeras, el sesgo cuadrático no respeta esa equivariancia. La identidad se aplica a una penalización semántica solo cuando sus descriptores se reordenan junto con los datos.
- **§11 C → §11 B2: entropía y varianza.** La cota de entropía da el intervalo invariante. La derivada y la varianza ponderada dan monotonía y un criterio explícito de unicidad; la varianza nula caracteriza los logits constantes y permite caracterizar la estacionariedad punto por punto.

## Cobertura de las 15 secciones

| Sección | Qué está verificado en esta biblioteca | Qué queda fuera o pendiente |
| --- | --- | --- |
| §1 | Conteo, probabilidad racional, centro arbitrario, radio real y umbral de saturación. | Exactitud empírica de un modelo. |
| §2 | No hay un módulo que formalice estas distribuciones. | Definir la ley y su reducción; no identificar redondeo con gaussiana discreta. |
| §3 | [Geometría del residual](R33_Residual.md): separación modular/real, condición exacta del mínimo, unicidad con inyectividad y puntos angulosos de la distancia. | Definir cualquier otro objetivo de modelado; no se afirma una conclusión de recuperación ni de rendimiento. |
| §4 | Se especificó la convención de ruido y sus hipótesis en la hoja. | Formalizar la recurrencia de varianza; no se ha probado muestreo exacto. |
| §5 | Se conserva la ecuación de Adam en la hoja. | No hay un teorema de convergencia ni una comprobación de implementación. |
| §6 | Equivarianza por reindexación conjunta, incluida la salida, y contraejemplo de posiciones fijas. | Especificar y comprobar un descriptor concreto; la regla general no valida su desempeño. |
| §7 | La hoja distingue la representación 2+1D de la extensión inválida a 3+1D. | Integrar las identidades de Clifford; fijar los coeficientes del modelo GNN. |
| §8 | La identidad física y la forma de atención están en la hoja. | Formalizar el Gram y sus propiedades; especificar los campos del modelo. |
| §9 | Rango a lo sumo uno y caracterización exacta de cancelación por fila y de todas las filas. | Interpretación física de los descriptores y utilidad empírica. |
| §10 | Se enuncian el signo de proximidad y el valor del juego mixto en la hoja. | Integrar las cotas y los casos de igualdad del juego; no atribuir eficacia por formularlo. |
| §11 | B1 y B2 bajo sus condiciones, criterio cuantitativo, y C con gradiente caracterizado en cada punto. | A: definición operativa de la distribución por par; falta también evidencia empírica de mejora. |
| §12 | La hoja identifica cuándo se anula el conmutador inicial. | Integrar en Lean la conjugación y sus invariantes; un operador no escalar no basta. |
| §13 | Equivalencia exacta del softmax desplazado y cotas de sus exponenciales y denominador. | Precisión y subdesbordamiento de una implementación concreta. |
| §14 | Identidades citadas con sus condiciones, no una formalización de todas las leyes. | Elegir un resultado concreto si se quiere demostrar algo sobre un modelo. |
| §15 | Umbrales en la hoja; el corte binomial se comprobó con aritmética exacta fuera de Lean. | Formalizar el corte y redondeos; potencia y resultados de muestras reales requerirían un protocolo. |

Las nuevas piezas se encuentran en [AttentionInvariants](../MathAudit/AttentionInvariants.lean) con [sus pruebas](../tests/AttentionInvariants.lean). Casos comprobados: un solo logit, coeficiente cero o no nulo, vector de claves constante o no constante, máximos empatados y permutaciones de puntuaciones, valores y consultas. Los teoremas y sus dependencias lógicas se comprueban con Lean 4.36.0 y Mathlib v4.36.0.
