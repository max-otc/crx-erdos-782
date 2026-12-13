module
public import OAI.NumberTheory.Vojta.Geometry.Boundary.ChartBounds
public import OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerBound
import all OAI.NumberTheory.Vojta.Geometry.Boundary.TruncatedCosts
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Boundary
public theorem grid_bound_charge {S I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    [Nontrivial A] {μ : Scale S} (M : Menu μ I A) : M.Bound charge :=
  M.bound_charge Jacobian.integerJacobianBound
#print axioms grid_bound_charge
