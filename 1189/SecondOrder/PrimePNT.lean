import PrimeCheby
import PrimeNumberTheoremAnd.MediumPNT
/-!
# Triangular prime sum from the proved medium-strength prime number theorem
-/
noncomputable section
namespace E1189.PrimeKernel

theorem theta_error : ThetaError := of_medium_pnt MediumPNT

theorem triangular_error : TriangularError := transfer theta_error

#print axioms triangular_error
end E1189.PrimeKernel
