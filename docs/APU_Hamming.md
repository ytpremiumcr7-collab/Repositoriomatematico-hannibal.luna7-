# Specific Move A · ▲AD-Hamming en APUs

**Bloque.** Recuperar candidatos parecidos entre análisis de precios unitarios (APUs) comparables. La salida es un par candidato, no un diagnóstico de fraude ni una calificación de proveedor.

**Entradas.** Un vocabulario congelado de insumos con unidad homologada; cantidades y precios comparables por moneda, fecha, unidad de obra y alcance. Para cada APU, sumar por insumo homologado las contribuciones cantidad × precio. Ausencia documentada es cero; un dato faltante no es cero. Excluir del índice entradas fuera de esquema, no finitas o sin representación. Conservar por separado cantidades, precios unitarios y total: el producto solo no identifica ninguno de los dos factores.

**Regla.** PCA de costos centrados, ajustado solo en entrenamiento. Convención de dimensiones y empates:

```text
x in R^d; W in R^(d x b); mu in R^d; b=256 si el rango lo permite
r = transpose(W) @ (x - mu)
bit_j = 1 si r_j >= 0; 0 si r_j < 0
packed[word] = sum(bit_j << (j % 32) para j en la palabra)
d_H = sum(popcount(packed_x[w] XOR packed_y[w]))
candidato = (d_H < 64)       # 63 entra; 64 y 65 no
```

```latex
b_j(x)=\mathbf{1}\!\left[(W^\top(x-\mu))_j\ge 0\right],\qquad
d_H(x,y)=\sum_{j=1}^{b}\mathbf{1}[b_j(x)\ne b_j(y)].
```

**Qué queda fijo.** Catálogo, unidades, limpieza, media, proyección y orden de bits versionados. Si se serializan palabras, usar uint32 little-endian, 8 palabras para 256 bits. Comparar solo descriptores de la misma versión. Por palabra, XOR tiene un bit prendido exactamente donde hay desacuerdo; las palabras particionan los índices. Así el resultado es exacto sobre los bits, no una aproximación por hardware. La búsqueda debe reordenar con una medida de valores originales (p. ej., composición y diferencias de costos y cantidades, por separado).

**Casos límite.** PCA no puede producir 256 ejes independientes con menos de 256 dimensiones o sin rango centrado suficiente; no rellenar con bits constantes y conservar el umbral. Una proyección enteramente cero no emite descriptor. Empates parciales se representan con 1 y conviene medir su frecuencia. En el dominio original Hamming es una pseudodistancia: entradas distintas pueden dar los mismos bits; dos rayos positivos coinciden para una proyección sin centro. Con centro fijo incluso cambiar escala puede cambiar bits: uniformar unidades antes de proyectar. Un cambio de signo de un eje invierte todo ese bit en ambos descriptores y conserva Hamming cuando no hay empates; con empates no hay esa garantía. Ejes repetidos, correlación y magnitudes descartadas impiden tratar PCA binario como una prueba estadística.

**Qué demostrar.** Una alternativa de comparación controlada es usar hiperplanos gaussianos independientes sobre vectores no nulos en el espacio preprocesado. Por simetría rotacional, las direcciones que separan dos vectores ocupan una fracción angular de \(\theta/\pi\); la independencia da la binomial por par, no para PCA.

```latex
\theta=\arccos\frac{u^\top v}{\lVert u\rVert\lVert v\rVert},\qquad
d_H\sim\operatorname{Binomial}(256,\theta/\pi).
```

```text
P(d_H < 64 | theta = pi/2) = 8.0389576943e-17
P(d_H < 64 | theta = pi/4) = 0.4760217910
```

Estos números no estiman falsos positivos o recuperación del corpus. Si se evalúan muchos pares, usar tasa por consulta y curvas de recuperación y precisión; no trasladar la cola por par a todo el índice. Comparar costo/coseno sin cuantizar, PCA binario e hiperplanos aleatorios; dividir por proyecto, familia de partidas y período para evitar fuga. Incluir negativos difíciles con la misma plantilla, positivos revisados y comparables, precisión/recuperación@k antes y después de reordenar y latencias p50/p95. Un histograma de márgenes alrededor de cero ayuda a separar discrepancias de redondeo de cambios reales de descriptor. No se midió Alcatel ni hay corpus APU como entrada de esta prueba.

**Pruebas reproducibles.** 65,536 pares de 8 bits (enumeración completa), los 256 índices unitarios, longitudes a ambos lados de los límites de palabra, máscara de relleno, casos 63/64/65, simetría y triángulo, entradas inválidas, controles de escalado y simulación de calibración angular. Las colas se contrastan con sumas enteras exactas.

```sh
python -B examples/apu_hamming.py
```

Referencia del modelo aleatorio: [Charikar, Similarity Estimation Techniques from Rounding Algorithms](https://doi.org/10.1145/509907.509965).

```sh
python -B examples/apu_hamming.py --native
```

El control opcional compila C++17 estricto y contrasta 1,285 pares de 256 bits
con Python (todos los índices, el umbral y una muestra binaria densa);
no mide velocidad en un teléfono.
