# Repositoriomatematico-hannibal.luna7-
hannibal.luna7 כריסטיאן רודריגז

- [Hipótesis originales](Mis%20hip%C3%B3tesis%20por%20validar): fuente de los enunciados, sin alterar.
- [Mapa de las 15 secciones](docs/Mapa_de_comprobaciones.md) y [ecuaciones corregidas](docs/Ecuaciones_Corregidas.md).
- [Biblioteca y pruebas Lean](docs/Biblioteca_Lean.md).
- [Auditoría integral y mejoras](docs/Auditoria_Integral.md).
- Controles nuevos: [selección de raíz B2](docs/B2_Seleccion_de_Raiz.md), [Ising por trayectoria](docs/Ising_Crecimiento_por_Trayectoria.md), [entropía de ofertas](docs/Entropia_de_Ofertas.md) y [Hamming en APUs](docs/APU_Hamming.md).
- [Cero 97M: mecanismo §11-A y piloto técnico](docs/Cero97_Cierre_11A.md).
- [Cero 97M: puertas de lanzamiento de Fase 1](docs/Cero97_Fase1.md).

Con Lean y Mathlib de la versión fijada, Python con NumPy y g++ con C++17:

```sh
lake update
lake exe cache get
python -B scripts/audit_repository.py --full
```

Sin el parámetro --full se ejecutan Lean, las enumeraciones y los controles deterministas sin repetir las campañas largas. Los tiempos de reloj y métricas derivadas se guardan, pero no se exigen iguales bit por bit.
