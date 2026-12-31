import Front1D13.StrassenOAI
import Front1D13.PermanentHCBorderTransfer
import Front1D13.FourLevelBorderHierarchy

/-!
# Verified `d13f23b7` Solution linking `OAI.Computability` and `OAI.Hierarchy`
-/

namespace Front1D13

open OAI.Computability.VPVNP OAI.Computability.BorderVNP OAI.Hierarchy MvPolynomial
open scoped BigOperators

#print axioms strassen_circuitSize_homogeneousComponent
#print axioms oai_borderApprox_of_inhomogeneous_projection
#print axioms oai_hamiltonian_borderSize_of_pProjects
#print axioms oai_permanent_borderSize_of_pProjects
#print axioms four_level_border_hierarchy_of_graph_classification

end Front1D13
