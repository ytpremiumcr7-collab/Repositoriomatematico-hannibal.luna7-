# Entropía de ofertas · pieza de auditoría

## Bloque

Detectar **patrones de precios que merecen revisión**. Una oferta atípica no prueba colusión y el número de ofertas no es una etiqueta. La hipótesis de rendimiento con expedientes correctamente etiquetados sigue pendiente.

## Entradas

- Una observación es un lote con dos o más ofertas válidas y estrictamente positivas. Comparar el mismo objeto, alcance, unidad, moneda, período, impuestos y reglas de admisión. Para el código de ejemplo, los importes son enteros en una unidad monetaria común mínima.
- Mantener la versión de la extracción, el tratamiento de revisiones, importes ausentes/incomparables y registros repetidos. Un registro duplicado se distingue de dos ofertas genuinas con el mismo precio; los empates genuinos se conservan.
- Para estimar la referencia, usar lotes comparables sin etiquetas de resultado; dejar fuera el lote evaluado. Definir de antemano estratos y un mínimo de cobertura por tamaño y mercado. No forzar una referencia de otro estrato si falta soporte.
- Para medir AUC, requerir decisiones independientes del detector, criterios de adjudicación documentados y ambos tipos de casos. “No se investigó” no equivale a “no hubo colusión”; los casos indeterminados no se convierten en negativos.

## Regla

**Señal A, cola baja de la entropía propuesta.**

```text
p_i = b_i / sum_j b_j
H = -sum_i p_i * ln(p_i)
D = ln(n) - H = KL(p || uniforme)
z_H = (H - mu_ref) / sigma_ref
flag descriptivo = z_H < -2, solo si sigma_ref > 0
```

H bajo indica **participaciones de precio desiguales**. A tamaño fijo, es la misma dirección que D alto, no la de precios uniformes. D expresa la distancia al máximo de ese tamaño; ni D ni H/ln(n) eliminan la necesidad de estratificar. La desviación típica muestral y el corte se estiman/congelan en referencia, sin reutilizar los casos de prueba. El corte z no es un p-valor y no tiene una tasa fija de falsos positivos sin hipótesis sobre la distribución y el ajuste de la referencia.

**Señal B, geometría de ofertas cercanas.**

```text
g_ij = |b_i - b_j| / max(b_i, b_j)
     = 1 - exp(-|ln(b_i) - ln(b_j)|)
N_tau = sum_{i<j} [g_ij <= tau] / C(n,2)
Resumen = (mínimo, mediana, N_tau) de los pares, con tau predefinido
```

Gaps bajos o N_tau alto indican ofertas cercanas, no concentración de una gran oferta. Si interesa tanto la casi igualdad como la separación, declarar **dos hipótesis** antes de ver los datos. Para un segundo contraste, por ejemplo, usar mediana baja para cercanía; no escoger después el resumen que dé el resultado más vistoso.

**Cola baja empírica opcional.** Con un score S definido antes de calibrar, la fila evaluada y m filas de calibración intercambiables dentro del estrato:

```text
p_low(S*) = (1 + #{j: S_j <= S*}) / (m + 1)
min(p_low) = 1/(m+1)
```

El rango con empates hacia arriba es conservador. Sin intercambiabilidad (deriva, grupos relacionados), no hay garantía; si se prueban varios scores o muchos lotes, controlar la multiplicidad según el uso. La referencia sin etiquetas describe lo inusual respecto a ella y no constituye por sí sola una referencia de “no colusión”.

## Qué queda fijo

- Usar logaritmo natural. Predefinir estratos, reglas de cobertura y exclusiones, sentido de cada score, tolerancia de cercanía y procedimiento de empates. Registrar versión/split.
- Para AUC, un score mayor debe predecir la clase positiva predeclarada: para **cola baja de H**, usar -z_H (o -H dentro de un solo estrato), no z_H con el signo invertido después de ver el test. Usar el score continuo, no el indicador z_H < -2.
- Separar ajuste, calibración y prueba. Agrupar lotes de un mismo procedimiento/repeticiones y bloquear compradores/proveedores relacionados cuando corresponda; dejar un período futuro y, si es posible, mercados/compradores fuera. No dejar que una revisión del mismo lote cruce divisiones. Reportar cobertura, AUC con intervalo de incertidumbre apropiado al agrupamiento, precisión/recobrado en el umbral congelado y comparación con un control sencillo de disponibilidad/geometría. Se trata AUC ≥ 0.70 como **meta a contrastar**, no como resultado; si el intervalo cruza 0.70, la evidencia no certifica superar ese corte.
- No publicar expedientes, nombres ni señalamientos como parte de esta pieza sintética.

## Casos límite

- n menor que dos, precio no positivo o importes no comparables: no puntuar. n = 2 es válido para calcular, pero no indica fraude. Un estrato constante queda sin z; con 18 ejemplos calibrados ni siquiera se puede alcanzar 0.05 en la cola discreta.
- Precios idénticos: H máximo y todos los gaps cero; un mercado competitivo o un precio de referencia también pueden producir empates. Una sola oferta enorme puede hacer H pequeño aunque muchas otras sean casi idénticas.
- Multiplicar todos los importes por un factor positivo (misma unidad) no cambia H ni los gaps. Sumar una constante no es invariante: empuja H hacia el máximo y contrae cada gap no nulo al subir todos los precios. La geometría no arregla un problema de importes ya redondeados.
- En binary64 los extremos sufren redondeo o subdesbordamiento; para precios enteros, los gaps del ejemplo son exactos como fracciones. No usar una tolerancia flotante para decidir si dos ofertas originales son iguales.
- Sin datos reales comparables no hay umbral calibrado, AUC ni conclusión sobre una licitación.

## Qué se demuestra

1. **Normalización y máximos.** p suma uno y no cambia al multiplicar todos los precios por el mismo factor positivo. D ≥ 0, D = 0 si y solo si todos los importes son iguales. Con n ≥ 2 y precios estrictamente positivos, 0 < H ≤ ln(n) en aritmética real, pero el ínfimo 0 se aproxima cuando una oferta domina toda la suma. La permutación de ofertas no cambia H. Sumar c > 0 mezcla p con la uniforme con peso de la uniforme nc/(Σb+nc); la concavidad estricta de H da el aumento de H salvo si ya eran uniformes.
2. **Geometría.** Los gaps están en [0,1), no cambian por escala y la lista ordenada es invariante bajo permutación. Todas las brechas son cero si y solo si todos los precios son iguales; el número de gaps cero es Σ_v C(m_v,2), con m_v la multiplicidad de cada precio. En n = 2, H decrece estrictamente con la única brecha: p_mayor = 1/(2−g), y la derivada de la entropía binaria respecto a p_mayor es ln((1−p_mayor)/p_mayor), negativa si p_mayor > 1/2.
3. **Controles contra generalizaciones.** Con (100, 100, 100, 100, 1) la mediana de gaps es cero, pero H no es máxima. Dos listas de precios elevando 2 a los exponentes (0,1,4,10,12,17) y (0,1,8,11,13,17) tienen exactamente las mismas distancias por pares sin etiquetas, aunque no se obtienen una de otra por traslación o reflexión en escala log y tienen H distinta. Las dos señales no son intercambiables. Además, cuatro lotes uniformes de tamaños (2,2,3,3) producen AUC = 1 si se define la clase como n = 2 y se usa −H; con las clases sintéticas equilibradas dentro de cada tamaño, la misma señal da AUC = 1/2. La AUC perfecta del primer caso solo recupera la etiqueta circular.
4. **Cola y evaluación.** Condicionado al multiconjunto de m+1 scores intercambiables, el índice evaluado es uniforme. Con “≤” cada empate recibe el mayor rango de su bloque; por tanto, para cada corte α, como máximo una fracción α de los índices puede dar p_low ≤ α. El código contrasta esta propiedad y calcula AUC como proporción de pares positivo-negativo bien ordenados, sumando medio punto por empate.

```sh
python -B examples/procurement_entropy_audit.py
```

Suite sintética: 3,900 vectores ordenados (n = 2…5, importes 1…5), 490 multiconjuntos con posibles empates cotejados para todos los rangos de corte, y 1,134 casos de AUC cotejados con su definición por pares. Son pruebas finitas de implementación y casos de borde, no una validación sobre expedientes.

## Puerta de entrada a datos mexicanos

[Compras MX](https://comprasmx.buengobierno.gob.mx/compras-mx) publica expedientes y contratos. Eso no garantiza, por sí solo, cobertura de precios de ofertas no ganadoras por lote. Primero comprobar identificadores, participantes, montos, moneda, fase y faltantes en una muestra; [OCDS](https://standard.open-contracting.org/latest/en/guidance/design/user_needs/) distingue ofertas de adjudicaciones. Una [resolución pública como DE-011-2016](https://www.cofece.mx/CFCResoluciones/docs/Asuntos%20Juridicos/V332/3/5238535.pdf) es fuente potencial para etiquetar solo los eventos efectivamente vinculados y documentados, no para etiquetar automáticamente todo el corpus. No se cruzaron casos ni se publicó un puntaje de ninguna persona, empresa o licitación.

## Puente con un baseline de dispersión

Si se quiere saber cuánto añade la entropía al coeficiente de variación (CV),
el siguiente control es comprobable en cada lote:

```latex
u_i=b_i/\bar b,quad
\mathrm{CV}^2=\frac1n\sum_i(u_i-1)^2,quad
\frac{\mathrm{CV}^2}{2\max_i u_i}
\le \log n-H
\le \frac{\mathrm{CV}^2}{2\min_i u_i}.
```

La derivada segunda de `u log u` es `1/u`. Taylor alrededor de `u=1`
acota el término cuadrático por los extremos del lote (su intervalo contiene
a 1), y el término lineal se anula al promediar. En lotes casi uniformes,
ambos límites se acercan a `CV²/2`: usar CV como rival simple y medir
rendimiento incremental, no contar las dos señales como evidencia independiente.
La enumeración de 3,900 vectores incluye esta desigualdad.
