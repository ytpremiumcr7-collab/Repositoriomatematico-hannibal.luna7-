# R6.4-B2 · Convergencia y cota de contracción

## Ecuaciones en limpio

Para una fila de logits $z=(z_i)$, $T>0$ y $p_i(T)=\operatorname{softmax}(z/T)_i$, sean
$$
\mu(T)=\sum_i p_i(T)z_i,\qquad
V(T)=\sum_i p_i(T)(z_i-\mu(T))^2.
$$

La derivada exacta de la entropía y la de la actualización B2 son:
$$
\frac{d}{dT}H(p(T))=\frac{V(T)}{T^3},
\qquad
f(T)=T_0+\lambda_H H(p(T)),\qquad
f'(T)=\lambda_H\frac{V(T)}{T^3}.
$$

Si $z_i\in[a,b]$ para todo $i$, definimos $\Delta=b-a$. La cota de varianza verificada es $0\le V(T)\le\Delta^2/4$. Para todo $T\ge L>0$, queda
$$
|f'(T)|\le K,\qquad K=\frac{|\lambda_H|\Delta^2}{4L^3}.
$$

## Qué se prueba

- **Sin contracción, si $T_0>0$ y $\lambda_H\ge0$.** La iteración parte de $T^{(0)}=T_0$ y es no decreciente y acotada en $[T_0,T_0+\lambda_H\log n]$. Converge al **menor punto fijo** del intervalo. No se afirma unicidad sin una hipótesis adicional.
- **Unicidad con un criterio suficiente explícito.** Para ambos signos se puede usar $L=T_0+\min(0,\lambda_H)\log n$ y $U=T_0+\max(0,\lambda_H)\log n$. Si $L>0$ y $|\lambda_H|\Delta^2<4L^3$, la actualización preserva $[L,U]$, es contractiva ahí y las iteradas convergen al punto fijo único. El criterio es **suficiente**, no necesario. Para $\lambda_H\ge0$, $L=T_0$.

## Verificación

Lean 4.36.0 con Mathlib v4.36.0, sin `sorry`. Las pruebas incluyen logits $(0,1)$: un caso con coeficiente positivo, otro con coeficiente negativo y otro en que $K\ge1$ pero se demuestra convergencia por monotonía. Que $K\ge1$ no significa que el mapa no pueda ser contractivo; significa que esta cota no lo certifica.

```sh
lake build
lake env lean -DwarningAsError=true tests/R64BQuantitative.lean
```

[Módulo Lean](../MathAudit/R64BQuantitative.lean) · [Teorema de B2 sobre el intervalo cerrado](R64B.md)
