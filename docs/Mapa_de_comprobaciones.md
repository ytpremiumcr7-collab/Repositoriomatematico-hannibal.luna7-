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

Los bloques se prueban también juntos mediante [pruebas de composición](Composicion_Lean.md): Gram → softmax reversible y softmax → mezcla de filas, entre otras conexiones.

## Cobertura de las 15 secciones

| Sección | Qué está verificado en esta biblioteca | Qué queda fuera o pendiente |
| --- | --- | --- |
| §1 | Conteo, probabilidad racional, centro arbitrario, radio real y umbral de saturación. | Exactitud empírica de un modelo. |
| §2 | [Plegado de una ley finita por fibras](../MathAudit/DiscretePushforward.lean). No fija la ley concreta. | Definir la ley y su reducción; no identificar redondeo con gaussiana discreta. |
| §3 | [Geometría del residual](R33_Residual.md): separación modular/real, condición exacta del mínimo, unicidad con inyectividad y puntos angulosos de la distancia. | Definir cualquier otro objetivo de modelado; no se afirma una conclusión de recuperación ni de rendimiento. |
| §4 | Recurrencia de varianza, fórmula transitoria y límite en el caso libre. | No se ha probado muestreo exacto ni el caso con gradiente. |
| §5 | Fórmula cerrada de momentos con entradas arbitrarias y masa exacta de los pesos. | No hay teorema de convergencia con gradientes arbitrarios. |
| §6 | Equivarianza por reindexación conjunta, incluida la salida, y contraejemplo de posiciones fijas. | Especificar y comprobar un descriptor concreto; la regla general no valida su desempeño. |
| §7 | Las nueve relaciones de Clifford de las matrices explícitas y la obstrucción para toda cuarta matriz que anticonmute con ellas. | Fijar coeficientes, transformaciones y activación de la GNN. |
| §8 | Gram simétrico y PSD, balance detallado y equivalencia entre uniforme estacionario, masas iguales por componente y simetría, bajo máscara simétrica con masa positiva. | Especificar los campos y el paso desde potenciales, si aplica al modelo. |
| §9 | Rango a lo sumo uno y caracterización exacta de cancelación por fila y de todas las filas. | Interpretación física de los descriptores y utilidad empírica. |
| §10 | Razones de probabilidades, orden estricto con contenido fijo el techo exacto y una columna pura que alcanza el mínimo mixto. | No se atribuye eficacia a la formulación. |
| §11 | B1 y B2 bajo sus condiciones, criterio cuantitativo, y C con gradiente caracterizado en cada punto. | A: [soporte y cancelación formalizados](Interfaces_AI_R64A.md); la [variante por par](Campo_Medio_y_Entropia_por_Par.md) tiene no cancelación caracterizada en filas sin máscara. Falta evidencia empírica de mejora. |
| §12 | Conmutación exacta, contraejemplo no escalar, y preservación de productos, traza y autoadjunción. | Fijar el operador del modelo; falta formalizar su dinámica exponencial. |
| §13 | Equivalencia exacta del softmax desplazado y cotas de sus exponenciales y denominador. | Precisión y subdesbordamiento de una implementación concreta. |
| §14 | Bayes algebraico y bloques reutilizables de Gibbs y Clifford. | Las demás leyes físicas conservan sus condiciones: no se han formalizado como leyes de la red. |
| §15 | Redondeo de mejoras, cortes binomiales exactos al 5 %: 32 para p=1/2; 35, 33 y 32 para los tres nulos racionales de §1, bajo independencia. | Potencia, dependencia y protocolos empíricos requieren hipótesis adicionales. |

Las nuevas piezas se encuentran en [AttentionInvariants](../MathAudit/AttentionInvariants.lean) con [sus pruebas](../tests/AttentionInvariants.lean). Casos comprobados: un solo logit, coeficiente cero o no nulo, vector de claves constante o no constante, máximos empatados y permutaciones de puntuaciones, valores y consultas. Los teoremas y sus dependencias lógicas se comprueban con Lean 4.36.0 y Mathlib v4.36.0.

[▲AI y nuevas interfaces de las secciones](Interfaces_AI_R64A.md): objetivo de Gibbs finito, verificación en Ising y contraste entre normalizadores centrados y masas originales.

[▲AI campo medio y R6.4-A por par](Campo_Medio_y_Entropia_por_Par.md): derivada y estacionariedad de la entropía de magnetización, regla de la cadena y condición exacta para que la entropía por par cambie la fila.

[▲AI Ising, propuesta local sesgada y Hastings](Ising_MH_Campo_Medio.md): equilibrio comprobado en la plaqueta; no cumple el criterio de aceleración en 10×10 ni 20×20. Se conserva como control negativo. [Decisiones pendientes por bloque](Definiciones_para_componer.md).

[Máscara estricta y grupos conectados](Mascara_Estricta_y_Grupos.md): iff exacto sobre claves válidas y criterio de salida; Gibbs preservada por propuestas geométricas simétricas, sin aceleración en el ensayo. Los tamaños grandes de la variante medida usan crecimiento no uniforme.

[Auditoría ampliada](Auditoria_Exhaustiva_Legos.md): reindexación de máscaras y detectabilidad por coordenada; pruebas finitas de conteo, grupos y frontera; comparación Wolff sin campo y control negativo con campo.

[Interfaces más fuertes](Interfaces_Mas_Fuertes.md): corrección exacta de una propuesta reversible bajo otro objetivo, sensibilidad de la salida por covarianza y raíz positiva de B2 sin contracción (única para coeficiente no positivo).

[Grupos monocromáticos y canales PCA](Grupos_Monocromaticos_y_PCA.md): elegibilidad inversa no implica simetría; corrección por conteos verificada. El piloto PCA está preparado y no sustituye la prueba con activaciones reales.

[Tres giros dirigidos](Puentes_Dirigidos.md): Gram simétrico con mezcla lenta, controles de diagnóstico a Gram fijo, y bisección certificada para una fila del mismo tipo de Gram.

[Auditoría integral y comando único de verificación](Auditoria_Integral.md).

[§15: contraste contra azar y contraste emparejado; §8: componentes bajo máscara](Contrastes_y_Componentes.md).
