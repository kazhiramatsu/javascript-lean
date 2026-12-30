import Test262GeneratorMetaSyntax
import Test262RegExpMeasuredSyntax

/-! Accept only d and u, independently, with no repeated flag.
Use a full literal reader. Slashes are excluded from the pattern
grammar, so an early delimiter never bypasses flag validation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpMeasured
open Objects
open Values (Text Datum)
open Objects.RegExpMeasured (Term Rule)


structure Literal where
  rule : Rule
  flags : Text
  deriving Lean.ToExpr, Repr

def admissible (f : Text) :=
  f == [] || f == [100] || f == [117] || f == [100,117] || f == [117,100]

def fromUnits (s f : Text) : Option Literal := do
  guard (admissible f && !s.isEmpty && s.length ≤ 512)
  let (t,[]) ← expression s.length .empty s | none
  guard (t.checked && t.names.length ≤ 128)
  return ⟨⟨t,f.contains 117,f.contains 100⟩,f⟩

def literal (name : String) : Option Literal := do
  let '/'::xs := bytes name | none
  let body := xs.takeWhile (fun c => c != '/')
  let '/'::fs := xs.dropWhile (fun c => c != '/') | none
  guard (body.all (fun c => 32 ≤ c.toNat && c.toNat < 127))
  fromUnits (body.map Char.toNat) (fs.map Char.toNat)

structure Parsed (s f : Text) (p : Literal) : Prop where
  flags : admissible f = true
  syntaxTree : expression s.length .empty s = some (p.rule.body,[])
  raw : p.flags = f
  unicode : p.rule.unicode = f.contains 117
  indices : p.rule.indices = f.contains 100
  separated : p.rule.body.skeleton.Legal p.rule.names
  references : p.rule.body.numbered p.rule.names.length = true
  bound : p.rule.names.length ≤ 128

theorem parsed (ok : fromUnits s f = some p) : Parsed s f p := by
  obtain ⟨_,mode,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨t,tail⟩,grammar,rest⟩ := Assign.bind_some_iff.mp rest
  cases tail with
  | cons => cases rest
  | nil =>
    obtain ⟨_,yes,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    obtain ⟨valid,bounded⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded yes)
    obtain ⟨name,refs⟩ := Objects.RegExpMeasured.legal valid
    obtain ⟨a,_⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded mode)
    exact ⟨(Bool.and_eq_true_iff.mp a).1,grammar,rfl,rfl,rfl,name,refs,of_decide_eq_true bounded⟩

end JsProof.Test262.RegExpMeasured
