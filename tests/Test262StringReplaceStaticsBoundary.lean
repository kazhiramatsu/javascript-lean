import Test262StringReplaceStatics
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringReplaceStatics.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringReplaceStatics.lexAll s | return false
  return (StringReplaceStatics.parse ts).isSome




private def edge (s : String) : Bool := Id.run do
  let .ok ts := lexAll s | return false
  return safe ts

private def column (s : String) : Bool := Id.run do
  let .ok ts := lexAll s | return false
  return (field .first (ts.map Lex.Token.kind)).isSome

private def tail (s : String) : Bool := Id.run do
  let .ok ts := lexAll s | return false
  return last (ts.map Lex.Token.kind)

private def phrase (s : String) : Values.Text := Assignments.ascii s
private def subject : Action := ⟨phrase "Xa!",phrase "a",1,phrase "Q",phrase "XQ!"⟩

theorem interposed : edge "}\r\nvar r" = true := by kernel_rfl
theorem excluded_insert : edge "}var r" = false := by kernel_rfl
theorem excluded_returns : edge "return\n'x';" = false := by kernel_rfl
theorem excluded_rebind : edge "return/*\r*/'x';" = false := by kernel_rfl
theorem initial : pattern "/(x|(y)|z)+/" = true := by kernel_rfl
theorem excluded_empty : pattern "/(x|()|z)+/" = false := by kernel_rfl
theorem mapped : column "'$1':RegExp.$1" = true := by kernel_rfl
theorem excluded_capture : column "'$1':RegExp.$2" = false := by kernel_rfl
theorem excluded_loop : tail "for(var ident in before) assert.sameValue(RegExp[ident],before[id]);" = false := by kernel_rfl
theorem excluded_extra : tail "for(var ident in before) assert.sameValue(RegExp[ident],before[ident]);0;" = false := by kernel_rfl

theorem dollars :
    (run subject ⟨[phrase "$`",phrase "$&$'"],[phrase "XX",phrase "a!!"]⟩).isSome = true := by kernel_rfl

theorem no_groups :
    (run subject ⟨[phrase "$1$&$2"],[phrase "X$1a$2!"]⟩).isSome = true := by kernel_rfl

theorem lost_dollar :
    (run subject ⟨[phrase "$1$&$2"],[phrase "Xa!"]⟩).isSome = false := by kernel_rfl

#print axioms JsProof.Test262.StringReplaceStatics.Boundary.interposed
#print axioms JsProof.Test262.StringReplaceStatics.Boundary.excluded_insert
#print axioms JsProof.Test262.StringReplaceStatics.Boundary.excluded_returns
#print axioms JsProof.Test262.StringReplaceStatics.Boundary.excluded_rebind
#print axioms JsProof.Test262.StringReplaceStatics.Boundary.initial
#print axioms JsProof.Test262.StringReplaceStatics.Boundary.excluded_empty
#print axioms JsProof.Test262.StringReplaceStatics.Boundary.mapped
#print axioms JsProof.Test262.StringReplaceStatics.Boundary.excluded_capture
#print axioms JsProof.Test262.StringReplaceStatics.Boundary.excluded_loop
#print axioms JsProof.Test262.StringReplaceStatics.Boundary.excluded_extra
#print axioms JsProof.Test262.StringReplaceStatics.Boundary.dollars
#print axioms JsProof.Test262.StringReplaceStatics.Boundary.no_groups
#print axioms JsProof.Test262.StringReplaceStatics.Boundary.lost_dollar

end JsProof.Test262.StringReplaceStatics.Boundary
