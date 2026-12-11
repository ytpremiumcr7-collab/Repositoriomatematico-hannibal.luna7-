# R6.4-B · Ecuaciones de temperatura adaptativa

Para un vector de logits $z=(z_1,\dots,z_n)$, se escribe $z/T=(z_1/T,\dots,z_n/T)$. La entropía usa el logaritmo natural.

$$
S(u)_i=\frac{e^{u_i}}{\sum_{j=1}^n e^{u_j}},
\qquad H(p)=-\sum_{i=1}^n p_i\log p_i.
$$

## B1 · Una actualización

$$
\boxed{T_{\mathrm{B1}}=T_0+\lambda_H H\bigl(S(z)\bigr)},
\qquad
P_{\mathrm{B1}}=S\!\left(\frac{z}{T_{\mathrm{B1}}}\right).
$$

## B2 · Iteración

$$
T^{(0)}=T_0,\qquad
T^{(k+1)}=T_0+\lambda_H H\!\left(S\!\left(\frac{z}{T^{(k)}}\right)\right).
$$

Si la iteración converge a un punto fijo positivo $T^\ast$, la ecuación de equilibrio y la atención resultante son:

$$
\boxed{T^\ast=T_0+\lambda_H H\!\left(S\!\left(\frac{z}{T^\ast}\right)\right)},
\qquad
P_{\mathrm{B2}}=S\!\left(\frac{z}{T^\ast}\right).
$$

La ecuación de equilibrio no garantiza por sí sola convergencia ni positividad. Una condición suficiente verificada es $T_0>0$, $\lambda_H\ge 0$ y que la actualización sea contractiva en $[T_0,\infty)$.

[Demostración en Lean](../MathAudit/R64B.lean) · [Informe de verificación](R64B.md)
