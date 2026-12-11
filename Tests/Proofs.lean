import Puzzles.Proof.Check
import Challenges

/-!
Proofs exported by the web app (`Tests/Proofs/*.proof.json`, written by
`WRITE_PROOFS=1 npm test` in `web/`), checked by the kernel with `#check_proof`. Run

    lake env lean Tests/Proofs.lean
-/

#check_proof "Proofs/S001.proof.json"
#check_proof "Proofs/S002.proof.json"
#check_proof "Proofs/S003.proof.json"
#check_proof "Proofs/S004.proof.json"
#check_proof "Proofs/S005.proof.json"
#check_proof "Proofs/S006.proof.json"
#check_proof "Proofs/S007.proof.json"
#check_proof "Proofs/S008.proof.json"
#check_proof "Proofs/S009.proof.json"
#check_proof "Proofs/B001.proof.json"
#check_proof "Proofs/B002.proof.json"
#check_proof "Proofs/B003.proof.json"

/-! A checked proof is an answer to the challenge it came from. -/

namespace Tests.Proofs

#check_proof "Proofs/S006.proof.json" : Challenges.Sudoku.S006.Challenge as s006
#check_answer s006 : Challenges.Sudoku.S006.Challenge using Sudoku.grid

#check_proof "Proofs/B003.proof.json" : Challenges.Binairo.B003.Challenge as b003
#check_answer b003 : Challenges.Binairo.B003.Challenge using Binairo.grid

end Tests.Proofs

/-- error: Tests/Proofs/S005.proof.json: the proof is about another puzzle than `Challenges.Sudoku.S006.Challenge` -/
#guard_msgs (error, drop info) in
#check_proof "Proofs/S005.proof.json" : Challenges.Sudoku.S006.Challenge
