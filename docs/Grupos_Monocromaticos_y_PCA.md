# Grupos de espín uniforme y canales PCA

## ▲AI: el soporte es reversible; la propuesta no necesariamente es simétrica

Sea $N_s(k,\sigma)$ el número de grupos geométricos elegibles de tamaño $k$ y espín $\sigma$ en el estado $s$. Tras fijar uniformemente tamaño y signo, el peso de una oferta concreta es $c/N_s(k,\sigma)$, con $c=1/(2K_{\max})$. Si la lista está vacía, **se queda en el estado**. No se vuelve a elegir signo o tamaño: hacerlo cambiaría la normalización de la oferta.

El grupo $G$ sigue siendo elegible al invertirlo y al invertir también el signo elegido. No se conserva, en general, el **número** de otros grupos elegibles. Por ejemplo, con cuatro espines positivos y $k=1$, proponer un sitio concreto tiene probabilidad $1/8$; después de invertirlo, regresar desde el único espín negativo tiene probabilidad $1/2$. Ambas transiciones existen, pero no pesan lo mismo.

```text
a = N_s(k, sigma)
b = N_s_prime(k, -sigma)
q_forward = c/a
q_reverse = c/b
alpha = min(1, exp(-beta*(E(s_prime)-E(s))) * a/b)
```

Lean verifica la involución, la pertenencia al conjunto inverso, que la simetría es equivalente a la igualdad de los dos conteos y el balance del flujo corregido para una oferta elegible. El flujo es el mínimo de los dos flujos posibles; **la aceptación por sí sola no es simétrica**. Para espines binarios y grupos no vacíos, dado el estado inicial y final, el grupo es exactamente el conjunto de coordenadas que cambiaron y el signo queda determinado. Las ofertas vacías y los rechazos completan la diagonal.

## Verificación y diseño experimental

Después de compilar el balance en Lean se enumeraron los 16 estados de la plaqueta, cuatro topes y cuatro temperaturas. Para cada matriz se comprueban soporte reversible, asimetría, balance y estacionariedad, con la fórmula incorrecta sin cociente de conteos como control negativo. Los [datos exactos por enumeración](../results/ising_mono_plaquette.csv) guardan los errores de ambas versiones: omitir el cociente produce un error de estacionariedad de 0.00928–0.06250; con la corrección es a lo sumo 1.2 × 10⁻¹⁶. Se calculan con coma flotante.

En mallas 10×10 y 20×20, para el tope **4** se enumeran todos los grupos conectados de cada tamaño y se mantienen los conteos por signo. La implementación calcula el conteo inverso provisional antes de modificar el estado y reconstruye la energía, magnetización y conteos al finalizar cada corrida. Control: flip local por sitio uniforme, sin prefijar el signo. Cinco semillas y $T=1,1.5,2$: 60 corridas incluidas las de control, 3000 registros de calentamiento y 12 000 medidos. Se guardan sitios propuestos, tasa de ofertas vacías, aceptación condicionada y total, cambios de signo, energía y eficiencia por reloj. Registros comparables por sitios propuestos esperados, no por número igual de ofertas. El criterio de rapidez no se infiere de balance ni de tasa de aceptación.

**Resultado medido:** las seis condiciones con tope 4 redujeron la autocorrelación de energía por sitios propuestos (razón de costo **0.18–0.38**), pero ninguna ganó en eficiencia por reloj: **0.14–0.41×** las muestras efectivas de energía por segundo del flip local. A 10×10 y $T=2$, por ejemplo, la autocorrelación fue 1.30 frente a 4.18 registros, pero el núcleo corregido costó alrededor de 0.47 s frente a 0.034 s; hubo 9 cambios de signo frente a 10. Es evidencia de que mejora *la dinámica por trabajo de espines* en la implementación probada, no una victoria por costo real de computación. No hubo evidencia de mejores cruces de fase.

No se ha ejecutado el diseño de tope 8/16 en las mallas grandes. Enumerar todos los grupos y mantener sus conteos inversos domina rápidamente el costo. Un generador distinto solo puede sustituir esta pieza si puede calcular su probabilidad directa e inversa, o si se prueba el balance por otra vía. No se extrapola al intervalo completo de temperaturas ni se afirma un resultado sobre todos los grupos que dependen del espín.

[Resumen numérico](../results/ising_mono_summary.csv) · [Corridas por semilla](../results/ising_mono_seeds.csv).

## §11-A: decisión operativa PCA, primera prueba congelada

Tomaría **PCA con K=4, temperatura de canales 1 y λ=0.1** como piloto, no como valores óptimos. Se centra con la media del entrenamiento; las componentes se calculan solo con el conjunto de entrenamiento y se congelan para evaluación. Se fija el signo de cada componente con la carga de mayor magnitud positiva. En autovalores repetidos, esta regla no determina una base única en el subespacio: se registra el aviso y se guarda la matriz concreta. Si se quiere medir concentración de **energía** en vez de entropía de un softmax de coordenadas con signo, usar otra definición, por ejemplo normalizar cuadrados; no son equivalentes. Incluso con $K=d_v$ el softmax de PCA no es una entropía intrínseca, independiente de la base. Si depende solo de $V_j$, $H_{ij}$ no depende de la consulta $i$ salvo por el soporte de máscara.

El [programa PCA](../examples/pca_attention_probe.py) tiene pruebas sintéticas (no se presentan como datos reales) y acepta un archivo con activaciones reales exportadas: `train[M,d]`, `values[N,d]`, `logits[Q,N]`, `mask[Q,N]`, para una capa/cabeza identificada. El diagnóstico por fila divide $\lVert\Delta y_i\rVert$ entre la norma RMS de los valores válidos (con piso explícito); fila vacía devuelve cero. El control con K=1 y el control con λ=0 recuperan la atención original estrictamente enmascarada.

```sh
python -B examples/pca_attention_probe.py
python -B examples/pca_attention_probe.py --input activaciones.npz --k 4 --tau 1 --lam .1
python -B examples/ising_mono_report.py --out results --exact-only
python -B examples/ising_mono_report.py --out results
```

No se giró la retícula ni se abrieron huecos nuevos. Lo que queda para datos reales es fijar checkpoint, capa/cabeza, lote de entrenamiento y lote separado de evaluación, y decidir si la lectura de entropía será solo diagnóstico o una entrada de la capa siguiente.
