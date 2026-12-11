# ▲AI y R6.4-A: condiciones exactas de no nulidad

## ▲AI · Entropía de magnetización

\[
h(m)=-p_+\log p_+-p_-\log p_-,\quad p_\pm=(1\pm m)/2,\qquad
H_{\rm mf}(m)=\sum_i h(m_i).
\]

Para \(m\in(-1,1)\),
\[
h'(m)=-\tfrac12\log\!\left(\frac{1+m}{1-m}\right),
\qquad h'(m)\ne0\ \Longleftrightarrow\ m\ne0.
\]
No requiere \(\beta\ne0\) ni campo local no nulo: son condiciones de otro bloque, el de autoconsistencia. El borrador derivaba \(h'\) en lugar de \(h\); eso prueba otra cosa. Los extremos tienen entropía cero y no son puntos diferenciables. Si se construye \(m=\tanh a\) a partir de un campo \(a\), entonces \(p_+=\operatorname{sigmoid}(2a)\), no \(\operatorname{sigmoid}(a)\).

La derivada del total en dirección \(v\) es \(\sum_i h'(m_i)v_i\); es cero en **todas** las direcciones si y solo si todas las magnetizaciones son cero. Si los \(m_i\) son funciones diferenciables de un estado continuo, la fórmula de conexión es:

\[
\partial_{s_k}H_{\rm mf}(m(s))=\sum_i h'(m_i(s))\,\partial_{s_k}m_i(s).
\]

Solo se reduce a un producto si las demás derivadas cruzadas se anulan. La prueba con la trayectoria \(m(t)=(1/2+t,1/2-t)\) verifica que ambas pendientes de entropía son no nulas en \(t=0\) pero la derivada compuesta en esa dirección vale cero. Un punto fijo de campo medio calculado independientemente del estado también deja la derivada compuesta en cero. Esto verifica la entropía del modelo producto, no identifica su valor con la entropía del Ising correlacionado.

**Antes de comparar en Ising.** La dinámica gaussiana sobre reales no es por sí sola una transición en espines \(\pm1\); proyectar con el signo tampoco preserva automáticamente la ley objetivo. Una opción que usa la interfaz ya probada es construir una **propuesta** discreta a partir del campo medio y corregirla con Metropolis–Hastings contra el Gibbs original. Haría falta fijar y verificar la propuesta (incluido su soporte) antes de llamarla ▲AI. No equivale a validar la ecuación continua. Campo medio puro es un resultado variacional, no una cadena de espines con tiempo de autocorrelación comparable.

Para un ensayo de **muestreo**, usar la misma distribución Gibbs como referencia, comparar error de energía y magnetización frente a ella y reportar eficiencia por evaluación de energía o tiempo. Definir calentamiento, varianza no nula y ventanas por adelantado; el estimador de la media de \(N\) observaciones suma de \(t_0\) a \(t_0+N-1\). Una convención usual es \(\tau_{\rm int}=1/2+\sum_{k\ge1}\rho_k\) (ESS aproximado \(N/(2\tau_{\rm int})\)). No confundir tiempo a una tolerancia respecto a una referencia con una prueba de mezcla. Para un ensayo de **optimización** separado, una disminución relativa usaría \((E_{\rm base}-E_{\rm candidato})/|E_{\rm base}|\) con \(E_{\rm base}\ne0\): el denominador con signo del borrador invierte el criterio cuando la energía es negativa. No se corrió el ensayo de 10×10 ni 20×20.

## §11-A · Entropía por par

Para una consulta fija y \(d>0\) canales auxiliares:
\[
p_j(k)=\operatorname{softmax}_k(a_{jk}),\quad
H_j=H(p_j),\quad
P_j=\operatorname{softmax}_j(z_j-\lambda_HH_j).
\]
Separamos los logits de canal \(a_{jk}\) de los valores \(V_j\): sin una regla que los vincule, la distribución es sobre **canales**, no sobre los vectores de valor. Lean demuestra, para una fila no vacía sin máscara:
\[
P\ne\operatorname{softmax}(z)
\quad\Longleftrightarrow\quad
\lambda_H\ne0\ \land\ \exists j,k,\ H_j\ne H_k.
\]
La razón \(P_j/P_k\) se multiplica exactamente por \(e^{-\lambda_H(H_j-H_k)}\) respecto a la razón base. Un solo canal cancela siempre. Incluso distribuciones distintas pueden tener la misma entropía: reordenar los canales y sumar un desplazamiento común a sus logits deja su entropía intacta. Con dos claves, las distribuciones uniformes y \((1/4,3/4)\) sí dan un testigo que cambia la fila para todo \(\lambda_H\ne0\). Esto caracteriza el efecto sobre probabilidades, no sobre la salida final si los valores coinciden, ni demuestra utilidad empírica.

[Campo medio en Lean](../MathAudit/MeanFieldEntropy.lean) · [Atención por par en Lean](../MathAudit/PairEntropyAttention.lean) · [Pruebas](../tests/MeanFieldPair.lean).

## Ecuaciones para copiar

```latex
h(m) = -\sum_{\epsilon\in\{-1,+1\}}\frac{1+\epsilon m}{2}\log\frac{1+\epsilon m}{2}
h'(m) = -\frac12\log\frac{1+m}{1-m},\qquad -1<m<1
\partial_{s_k}H_{\mathrm{mf}}(m(s))=\sum_i h'(m_i(s))\partial_{s_k}m_i(s)
p_j(k)=\operatorname{softmax}_k(a_{jk}),\quad H_j=H(p_j),\quad P=\operatorname{softmax}(z-\lambda_H H)
P\ne\operatorname{softmax}(z)\iff\lambda_H\ne0\ \land\ \exists\,j,k:\ H_j\ne H_k
```

```text
p_plus = (1 + m) / 2; p_minus = (1 - m) / 2
h(m) = -p_plus*log(p_plus) - p_minus*log(p_minus)
h_prime(m) = -0.5*log((1+m)/(1-m))         # -1 < m < 1
d_ds[k](H_mf) = sum_i h_prime(m[i]) * d_ds[k](m[i])
p[j,:] = softmax_channels(a[j,:])
H[j] = entropy(p[j,:])
P = softmax_keys(z - lambda_H*H)
changes = (lambda_H != 0) AND exists j,k with H[j] != H[k]
```
