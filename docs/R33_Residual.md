# §3 · Residual modular y mínimo euclídeo

## Ecuaciones en limpio

Sea $A:E\to F$ una aplicación lineal continua entre espacios reales, con producto interno en $F$. En el modelo real **sin reducción**, escribimos $b=As+e$ y $L(x)=\|Ax-b\|^2$. Lean verifica:

$$
L(s+v)-L(s)=\|Av\|^2-2\langle Av,e\rangle .
$$

$$
\boxed{s\text{ minimiza }L\quad\Longleftrightarrow\quad
e\perp\operatorname{ran}A\quad\Longleftrightarrow\quad
\forall v,\;\langle Av,e\rangle=0.}
$$

En coordenadas euclídeas, la última condición se escribe $A^\top e=0$. **No requiere inyectividad.** Si $A$ es inyectiva y se cumple la ortogonalidad, el mínimo en $s$ es único. Si no se cumple, existe un punto con pérdida estrictamente menor que la de $s$.

La derivada de la pérdida real, en la dirección $v$, es

$$
D L(x)[v]=2\langle Ax-b,Av\rangle .
$$

Para esta pérdida cuadrática, la derivada nula equivale a mínimo global.

## Dos contraejemplos distintos

1. **Error no nulo con mínimo intacto.** Con $Ax=(x,0)$, $s=0$ y $e=(0,1)$, la pérdida es $x^2+1$. $A$ es inyectiva, $e\neq0$ y el único mínimo sigue en $x=0$. Por eso no es cierto que cualquier error no nulo desplace el minimizador.
2. **El residual modular y el real no se identifican.** Un múltiplo entero no nulo de $q$ es cero módulo $q$ y tiene cuadrado real positivo. Caso exacto: $3\cdot6-1=17$, que es cero módulo 17 y tiene cuadrado 289.

## Dónde falla la diferenciabilidad

En una ventana real de la distancia circular sin cuadrar, $D_q(t)=\min(|t|,q-|t|)$ para $|t|\le q$ y $q>0$. En torno a la coincidencia se reduce a $|t|$ y en torno al antípoda a $q/2-|t|$, usando la coordenada local centrada en cada punto. Lean verifica ambas formas locales y la no diferenciabilidad en ambos centros. Sobre el conjunto discreto, no hay un gradiente euclídeo intrínseco; esto no descarta definir extensiones o modelos discretos distintos.

No se deriva de estas identidades un límite de desempeño para un algoritmo. En una comparación con azar uniforme, la fórmula de [§1](UniformToroidalReal.md) da exactamente $1665/3329$ para $q=3329$ y $\tau=q/4$, no $1/2$.

[Módulo Lean](../MathAudit/ResidualGeometry.lean) · [Pruebas](../tests/ResidualGeometry.lean)
