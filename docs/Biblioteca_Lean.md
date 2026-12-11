# Biblioteca Lean de comprobaciones matemáticas

Lean 4.36.0 y Mathlib v4.36.0. Los módulos contienen únicamente las afirmaciones formalizadas y verificadas; el documento original de hipótesis permanece separado.

| Módulo | Contenido | Evidencia |
| --- | --- | --- |
| [MathAudit.R64C](../MathAudit/R64C.lean) | Entropía de softmax, invariancia, cotas y gradiente euclidiano | [Informe R6.4-C](R64C.md) |

Desde la raíz del repositorio, con Elan instalado:

```sh
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true tests/R64C.lean
```

Para importar toda la biblioteca, usa `import MathAudit`. Para usar solo esta comprobación, usa `import MathAudit.R64C`. Los enunciados de R6.4-C conservan el espacio de nombres `AuditoriaUsuario`.

Cada comprobación nueva puede agregarse como un módulo independiente bajo `MathAudit/`, con un informe en `docs/` y su importación en `MathAudit.lean`. No se incluyen archivos de checksum ni productos de compilación.
