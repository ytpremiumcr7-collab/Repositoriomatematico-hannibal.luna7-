# R6.4-B2 · La raíz que devuelve el solver importa

B2 itera \(T\gets f(T)=T_0+\lambda H(\operatorname{softmax}(z/T))\). Para \(\lambda\ge 0\), la iteración que parte de \(T_0\) selecciona el **menor** punto fijo, no uno cualquiera. Este [resultado de la biblioteca Lean](R64B_Cuantitativo.md) tiene una consecuencia práctica: bisección en todo el intervalo no necesariamente implementa el mismo mapa de atención.

## Contraejemplo reproducible

Para \(z=(0,1)\), \(T_0=1/20\) y \(\lambda=2\), escribimos \(x=1/T\), \(q=e^{-x}\) y
\[
H(T)=\log(1+q)+\frac{xq}{1+q},\qquad
g(T)=T-T_0-2H(T).
\]
Los signos de \(g\) en \(T=1/20,1/10,1/2,2\) son respectivamente \(-,+,-,+\). En particular:

- En \(1/20\), \(H>0\).
- En \(1/10\), \(H\le 11e^{-10}<11/1000\), usando el término de grado 6 de la serie de \(e^{10}\).
- En \(1/2\), \(e^2<8\) y \(\log(1+q)\ge q/(1+q)\) dan \(H>1/3\). Para \(e^2<8\), la suma de Taylor hasta grado 4 es 7 y la cola es a lo sumo \((4/15)/(1-1/3)=2/5\).
- En 2, \(H\le\log2<3/4\); para la última desigualdad basta la serie de \(e^{3/4}\) hasta grado 2.

Por continuidad hay tres raíces distintas. Para cualquier par de logits con brecha \(\delta>0\), tomando \(x=\delta/T\), se tiene
\[
H'(T)=\frac{x^3}{4\delta\cosh^2(x/2)}.
\]
La derivada de esta expresión respecto a \(x\) tiene el signo de \(3-x\tanh(x/2)\), que cambia de signo exactamente una vez. Así, \(H'(T)\) es estrictamente creciente hasta su máximo y después estrictamente decreciente. Para \(\lambda>0\), \(g'(T)=1-\lambda H'(T)\) tiene a lo sumo dos ceros, por lo que el teorema de Rolle descarta cuatro raíces. Por tanto, **hay exactamente tres** en el contraejemplo. Este límite de tres corresponde a **dos logits**, no a filas de dimensión arbitraria.

El punto medio del intervalo completo \([T_0,T_0+2\log2]\) es \(T_0+\log2\in(0.74,0.75)\), donde el residuo es negativo, como certifica la prueba racional. La primera decisión de bisección descarta las dos raíces inferiores. En cambio, por monotonía, la iteración desde \(T_0\) converge a la primera. Bisección sobre el intervalo **aislado** \([1/20,1/10]\) coincide con esa selección, por la prueba de exactamente tres raíces.

| Método | Temperatura aproximada | Probabilidad del logit 1 |
| --- | ---: | ---: |
| Iteración desde \(T_0\) | 0.050000086571 | 0.999999997939 |
| Bisección en intervalo aislado | 0.050000086571 | 0.999999997939 |
| Bisección en intervalo completo | 1.298293315773 | 0.683573234186 |

La raíz intermedia está en \((0.26508662804,0.26508662805)\). El residuo puede ser casi cero tanto en la raíz menor como en la mayor; eso, por sí solo, no certifica la rama.

## Verificación

```sh
python -B examples/b2_branch_selection.py
```

Este control separa tres niveles: signos certificados con intervalos racionales, conteo de raíces probado arriba por cálculo elemental, y trayectorias numéricas usadas como regresión. No añade un nuevo teorema Lean sobre raíces múltiples.

**Contrato para un reemplazo de B2:** si debe emular la iteración iniciada en \(T_0\), exigir unicidad demostrada o aislar la raíz menor antes de bisecar. Si se acepta otra rama, declararla como una decisión del modelo. El [caso de coeficiente negativo con raíz única y ciclo iterativo](Puentes_Dirigidos.md) no presenta esta ambigüedad.
