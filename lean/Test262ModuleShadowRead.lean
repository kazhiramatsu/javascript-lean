import Test262ModuleImportFailureError
import Test262ModuleSourceExport
import Test262ModuleCoordinationSyntax
import Test262ModuleNamespaceInternal

/-!
ShadowRealm.importValue with a literal module request, an export name
and a complete promise chain. The rejected import client explicitly
throws if the promise fulfills. The success client would propagate a
rejection to $DONE. Dependency parsing is isolated from the caller.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.ModuleShadow
open Values
open Modules (File)

inductive Expect where
  | number (n : Nat)
  | typeError
  deriving Repr, DecidableEq

structure Client where
  request : String
  key : String
  expected : Expect
  deriving Repr

inductive Dependency where
  | variableDecl (key : String) (n : Nat)
  | raises (msg : Text)
  | badSequence
  deriving Repr

namespace Read
open JsProof.Test262.Runtime (Tokens)
open ModuleAsync.Read (take sameLine)
open ModuleCoordination.Read (specifier)
open ModuleSourceRealm.Read (same ending)

def arrow (ts : Tokens) : Option Tokens := do
  guard (sameLine ts)
  take [.arrow,.lc] ts

def thrown (ctor : String) (ts : Tokens) : Option (Text × Tokens) := do
  let u ← take [.word "throw"] ts
  guard (sameLine u)
  let ⟨.str text,_⟩::t ← take [.word "new",.word ctor,.lp] u | none
  return (text,← take [.rp,.semi] t)

def rejection (ts : Tokens) : Option Tokens := do
  let (_,t) ← thrown "Test262Error" (← arrow (← take [.lp,.rp] ts))
  let u ← arrow (← take [.rc,.comma,.word "err"] t)
  ending (← take (same ++ [.word "Object",.dot,.word "getPrototypeOf",.lp,
    .word "err",.rp,.comma,.word "TypeError",.dot,.word "prototype"]) u)

def branch (ts : Tokens) : Option (Expect × Tokens) := do
  if let some t := take [.word "x"] ts then
    let ⟨.number n,_⟩::u ← take (same ++ [.word "x",.comma]) (← arrow t) | none
    return (.number n,← ending u)
  return (.typeError,← rejection ts)

def client (ts : Tokens) : Option Client := do
  let ⟨.str ty,_⟩ :: t ← take (same ++ [.word "typeof",.word "ShadowRealm",.dot,
    .word "prototype",.dot,.word "importValue",.comma]) ts | none
  guard (ty == GeneratorMeta.ascii "function")
  let t ← take [.word "const",.word "r",.eq,.word "new",.word "ShadowRealm",.lp,.rp,.semi]
    (← ending t)
  let (request,t) ← specifier (← take [.word "r",.dot,.word "importValue",.lp] t)
  let ⟨.str key,_⟩ :: t ← take [.comma] t | none
  let (expected,t) ← branch (← take [.rp,.dot,.word "then",.lp] t)
  let [] ← take [.rc,.rp,.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] t
    | none
  return ⟨request,← Modules.Parse.ascii key,expected⟩

-- This is a particular early syntax failure, not a catch-all for
-- rejected input. Two adjacent IdentifierNames in expression position
-- cannot have an automatic semicolon inserted on the same line.
def invalid : Tokens → Bool
  | ⟨.word x,_⟩ :: ⟨.word y,false⟩ :: _ => Modules.juxtaposed x y
  | _ => false

def dependency (ts : Tokens) : Option Dependency := do
  if invalid ts then return .badSequence
  if let some (msg,[]) := thrown "Error" ts then return .raises msg
  let (key,t) ← ModuleLive.Parse.binding (← take [.word "export",.word "var"] ts)
  let [⟨.eq,_⟩,⟨.number n,_⟩,⟨.semi,_⟩] := t | none
  return .variableDecl key n

theorem syntax_error {ts} (ok : dependency ts = some .badSequence) :
    ∃ x y line more, ts = ⟨.word x,line⟩ :: ⟨.word y,false⟩ :: more ∧
      Modules.juxtaposed x y = true ∧
      Modules.violation ts = some (.adjacentIdentifiers false) := by
  have check : invalid ts = true := by
    unfold dependency at ok
    split at ok
    · assumption
    · split at ok
      · cases ok
      · obtain ⟨_,_,rest⟩ := Objects.Assign.bind_some_iff.mp ok
        obtain ⟨⟨_,_⟩,_,last⟩ := Objects.Assign.bind_some_iff.mp rest
        dsimp only at last
        split at last <;> cases last
  unfold invalid at check
  split at check
  · exact ⟨_,_,_,_,rfl,check,by simp only [Modules.violation,check,ite_true]⟩
  · contradiction

end Read
end JsProof.Test262.ModuleShadow
