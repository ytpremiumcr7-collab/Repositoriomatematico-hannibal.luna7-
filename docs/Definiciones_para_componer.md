# Definiciones pendientes para componer los próximos bloques

La biblioteca de Fer se revisa como piezas reutilizables: **hueco → pieza → interfaz → verificación individual y de composición**. Para cada propuesta conviene declarar qué entra, qué sale, qué se congela y qué pasa en los bordes. Un teorema de interfaz no sustituye las decisiones del modelo ni una medición.

| Bloque | Falta fijar para el siguiente paso, no para reabrir lo probado |
| --- | --- |
| ▲AI · Ising | La pieza medida ya fija campo medio homogéneo, congelado, rama positiva, propuesta local por sitio y corrección MH. La segunda pieza ya comparó grupos geométricos (uniforme hasta 4, crecimiento no uniforme por encima) sin aceleración; para otra variante, decidir cómo depende del estado, cómo se tratan ambas fases y cómo se calcula la propuesta inversa o el balance. Mantener la misma Gibbs y fijar costo, observables y criterio de mezcla antes de correr. |
| §1 y §15 · Métrica y contraste | Elegir por ensayo la unidad estadística, dependencia entre observaciones, nulo, margen absoluto si la referencia es cero, presupuesto, semillas, incertidumbre, ventanas y regla de aceptación. Para «convergencia», distinguir tolerancia operativa de una prueba de mezcla. |
| §2 · Ley de ruido | Elegir distribución finita por distancia cíclica o reducción modular de una ley sobre enteros que suma sobre representantes. Fijar escala de ruido y convenciones de borde. |
| §3–§5 · Dinámicas | Si se quiere comparar optimización, fijar dominio, función objetivo observable, gradiente exacto o estimado, correlación/varianza del ruido, precondicionamiento y parámetros del paso. No tratar la pérdida euclidiana y el residual modular como el mismo problema. |
| §6 · Atención semántica | Fórmula del descriptor y su escala/dimensión; qué se reordena; política sobre autoatención, empates, máscaras y fila vacía; exigir cero fuera de máscara si no se puede leer una clave prohibida. |
| §7 · Espinores | Elegir activación compleja, norma global, coeficientes de arista fijos o aprendidos, y qué transformaciones debe respetar la capa. Si se pide contracción, cota del operador conjunto, no solo de factores aislados. |
| §8 · Campos | Confirmar si E/B se observan o se derivan de potenciales; continuo o malla, derivadas, borde y operadores compatibles. Maxwell como identidad, restricción de entrenamiento o analogía, según el caso. |
| §9 · Incertidumbre | Elegir estimadores de $\Delta x,\Delta p$, unidades o normalización, y si se congelan o se aprenden; declarar si son solo proxies o representan un par de observables físicos. |
| §10 · Energía/juego | El pago estático ya está definido. Si se pretende una dinámica, fijar quién actualiza $P$ o $E$, en qué orden, con qué regla y qué observable o equilibrio se quiere probar. |
| §11-A · Entropía por par | Falta la fórmula de $a_{ijk}$ a partir de las entradas, significado/número de canales $k$ y su relación con $V$, ejes, máscara y política de filas vacías. Si depende de la salida anterior, definir el mapa completo, no asumir punto fijo. La no cancelación de la fila sin máscara y la invariancia por permutación ya están probadas. |
| §11-B/C · Entrenamiento | B2 está probado con logits fijos; para logits dinámicos especificar su actualización y orden. En C fijar signo del peso, suma o media entre filas/cabezas, datos y pérdida de tarea antes de comparar. |
| §12 · Conjugación | Elegir operador, estado inicial no trivial, observable y objetivo de la evolución en una aplicación no ofensiva; la identidad inicial no cambia y el espectro por sí solo no detecta evolución. |
| §13–§14 · Cálculo y física | Para estabilidad numérica: tipo de dato, máscara, tratamiento de NaN/inf y tolerancia frente a referencia. Para una ley física: observables, unidades, dominio y supuestos que la hacen aplicable al modelo. |

Para desbloquear varias piezas en una sola respuesta: **«bloque → entradas → fórmula/regla → qué queda fijo → casos límite → qué se quiere probar o medir»**. No hace falta repetir los teoremas verificados.

[Auditoría ampliada](Auditoria_Exhaustiva_Legos.md): la mezcla exacta local/64 en 10×10 también quedó como control negativo; Wolff sin campo es el control positivo. Si se diseña una variante nueva, compararla contra ambos y no solo contra flip puro.
