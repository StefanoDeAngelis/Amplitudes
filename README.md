# Amplitudes

A series of Mathematica packages I implemented and used over the years to handle Scattering Amplitudes computations. It contains several functions to work with Spinor Helicity Formalism, as well as d-dimension vectors and tensors.

Amplitudes is a collection of symbolic and numerical tools for studying scattering amplitudes in Wolfram Mathematica. It provides representations for spinor-helicity variables, Lorentz tensors, dimensional regularization objects, numerical kinematics, and tensor projections.

> [!NOTE]
> The latest implementation in this repository was developed with assistance from AI coding tools. The AI-assisted work was reviewed and integrated as part of the package development process.

## Features

- **Spinor-helicity formalism:** angle and square brackets, spinor chains, little-group transformations, spinor derivatives, and spinor component operations.
- **Dimensional algebra:** Lorentz indices, metrics, epsilon tensors, field strengths, traces, momenta, masses, Mandelstams, and dot products.
- **Tensor reduction:** external-momentum bases, Gram matrices, dual momenta, perpendicular metrics, unit tensors, and Wick contractions.
- **Numerical kinematics:** numerical spinors and momenta, internal twistors, kinematic configuration management, and parameter generation.

## Repository layout

| Path | Description |
| --- | --- |
| `Wolfram/SpinorHelicity.wl` | High-level spinor-helicity expressions and operations |
| `Wolfram/HelicityVariables.wl` | Basic symbolic and numerical spinor-helicity objects |
| `Wolfram/NumericalKinematics.wl` | Numerical kinematics and internal twistor setup |
| `Wolfram/DdimVariables.wl` | $d$-dimensional variables and tensor primitives |
| `Wolfram/DdimPackage.wl` | Manipulation of tensor expressions, traces, derivatives, and masses |
| `Wolfram/TensorReduction.wl` | Tensor projections and reductions in an external-momentum basis |

## Requirements

- Wolfram Mathematica for the `.wl` packages

## Using the Mathematica packages

Add the `Wolfram` directory to Mathematica's `$Path`, or use a notebook in the repository with a full path when loading a package:

```mathematica
$Path = Prepend[$Path, FileNameJoin[{Directory[], "Wolfram"}]];

Needs["DdimVariables`"];
Needs["DdimPackage`"];
Needs["HelicityVariables`"];
Needs["NumericalKinematics`"];
Needs["SpinorHelicity`"];
Needs["TensorReduction`"];
```

The package names correspond to the `.wl` files. Load only the packages needed for a calculation; `SpinorHelicity` and `DdimPackage` establish several contextual dependencies.

### Tensor reduction example

```mathematica
Needs["TensorReduction`"];

DeclareExternalMomenta[{p1, p2, p3}];

gram = GramMatrix[];
det  = GramDeterminant[];
inv  = InverseGramMatrix[];

ClearExternalMomenta[];
```

## Project status

These packages are research and personal-use tools rather than a replacement for established amplitude packages. APIs and behavior may change, and documentation is intentionally still being expanded as the implementation evolves.
