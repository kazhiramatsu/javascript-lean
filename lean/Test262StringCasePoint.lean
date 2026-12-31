import Test262StringCasePointScript
import Test262Source

/-! Proof-carrying source fragments. The exact script is built from
closed assertions, joined by literal line feeds. The same reconstructed
string must be echoed and checked against the input file by the host. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.StringCasePoint

-- The partition is an untrusted memory optimization. Every closed
-- assertion is checked independently. The balanced tree computes
-- both the proved source text and the text echoed to the host.
def partition (body : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut block : Array String := #[]
  let mut seen := false
  for row in body.splitOn "\n" do
    if row.trimAsciiStart.startsWith "assert." then
      if seen then
        out := out.push (String.intercalate "\n" block.toList)
        block := #[]
      seen := true
    block := block.push row
  return out.push (String.intercalate "\n" block.toList)

def Section (s : String) (count : Nat) : Prop :=
  ∃ p, Reads s p ∧ Runs p ∧ p.length = count

structure Piece where
  source : String
  count : Nat
  proof : Section source count

def validate (s : String) : Bool :=
  match parse s with
  | some t => t.check
  | none => false

def Piece.leaf (s : String) (ok : validate s = true) : Piece :=
  ⟨s,1,by
    unfold validate at ok
    split at ok
    next t parsed => exact ⟨[t],.assertion parsed,.step (verified ok) .done,rfl⟩
    next => cases ok⟩

def Piece.join (a b : Piece) : Piece :=
  ⟨a.source ++ "\n" ++ b.source,a.count + b.count,by
    obtain ⟨p,first,run₁,left⟩ := a.proof
    obtain ⟨q,second,run₂,right⟩ := b.proof
    exact ⟨p ++ q,.join first second,run₁.append run₂,by rw [List.length_append,left,right]⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ header body p, effective = script strict (header ++ body) ∧ headerOK header = true ∧
    Reads body p ∧ p ≠ [] ∧ Runs p

theorem pass {src header : String} {part : Piece} (bind : src = header ++ part.source)
    (comment : headerOK header = true) (positive : 0 < part.count) :
    ∀ strict, Pass strict (script strict src) := by
  obtain ⟨p,parsed,run,length⟩ := part.proof
  intro strict
  refine ⟨header,part.source,p,congrArg (script strict) bind,comment,parsed,?_,run⟩
  intro empty
  rw [← length,empty] at positive
  exact Nat.lt_irrefl 0 positive

end JsProof.Test262.StringCasePoint
