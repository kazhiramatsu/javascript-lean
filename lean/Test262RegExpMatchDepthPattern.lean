import Test262RegExpMatchSlots
import ObjectRegExpOptionalClass
import Test262RegExpUnicodeScan

/-! Only a final, standalone quantified capture may be lowered
to greedy optional choice. It cannot be revisited by an outer repetition.
Keep its source position and one slot, including on the unmatched arm. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpMatchDepth
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpOptionalClass (optional)
open Objects.RegExpMeasured (Term)

def shorthand : Nat → Option EscapedClasses.Kind
  | 68 => some .digit
  | 83 => some .space
  | 87 => some .word
  | _ => none

def withTail (s f before : Text) (kind : EscapedClasses.Kind) : Option Literal := do
  guard (RegExpMeasured.admissible f && !before.contains 124 && s.length ≤ 64)
  let (base,[]) ← RegExpMeasured.expression before.length .empty before | none
  let u := f.contains 117
  let t := Term.seq base (optional kind s u)
  guard (t.checked && t.names.length ≤ 128)
  return ⟨⟨t,u,f.contains 100⟩,f⟩

theorem tail_checked (ok : withTail s f before kind = some p) :
    ∃ base, RegExpMeasured.expression before.length .empty before = some (base,[]) ∧
      before.contains 124 = false ∧ p.flags = f ∧
      p.rule.body = Term.seq base (optional kind s (f.contains 117)) ∧
      p.rule.names = base.names ++ [none] ∧
      p.rule.body.skeleton.Legal p.rule.names ∧
      p.rule.body.numbered p.rule.names.length = true := by
  obtain ⟨_,valid,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨base,rest⟩,parse,more⟩ := Assign.bind_some_iff.mp more
  cases rest with
  | cons => cases more
  | nil =>
    obtain ⟨_,checked,done⟩ := Assign.bind_some_iff.mp more
    cases done
    have pass := (Bool.and_eq_true_iff.mp (GeneratorMeta.guarded checked)).1
    have yes := (Bool.and_eq_true_iff.mp (GeneratorMeta.guarded valid)).1
    have sep : before.contains 124 = false := by
      have no := (Bool.and_eq_true_iff.mp yes).2
      cases eq : before.contains 124 with
      | false => rfl
      | true => rw [eq] at no;cases no
    refine ⟨base,parse,sep,rfl,rfl,?_,
      Objects.RegExpMeasured.legal pass⟩
    change base.names ++ (optional kind s (f.contains 117)).names = _
    rw [RegExpOptionalClass.optional_names]

def literal (src : String) (subject : Text) : Option Literal := do
  let '/'::xs := bytes src | none
  let body := xs.takeWhile (fun c => c != '/')
  let '/'::tail := xs.dropWhile (fun c => c != '/') | none
  guard (body.length ≤ 512 && body.all (fun c => 32 ≤ c.toNat && c.toNat < 127))
  let raw := body.map Char.toNat
  let f := tail.map Char.toNat
  match raw.reverse with
  | 63 :: 41 :: c :: 92 :: 40 :: rest => withTail subject f rest.reverse (← shorthand c)
  | _ => RegExpMeasured.fromUnits raw f

def call (m : RegExpDirectional.Method) (src : String) (s : Text) : Option RegExpMeasured.Expr :=
  (literal src s).map fun p => ⟨m,p,s⟩


end JsProof.Test262.RegExpMatchDepth
