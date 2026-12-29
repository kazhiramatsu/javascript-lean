import Test262StringUnitsRead

/-!
A proof for both Script modes establishes every comparison and the final failed loop test. The grammar uses no dynamically compiled code, callback, spread, sparse element, alternate declaration, or source rewrite.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringUnits
open Values (Text Number)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Heap Object Descriptor)
open Objects.Strings.Series (fromCode single addition Sum Singleton)
open AnnexProperty (allowed permit)

def evalScript : Program → Option Unit
  | .sequence qs => do
    guard (!qs.isEmpty)
    series qs
  | .loop p => execute p

def Proved : Program → Prop
  | .sequence qs => (!qs.isEmpty) = true ∧ ∀ q ∈ qs, Agrees q
  | .loop p => Complete p ∧ Iterate p 0 p.xs.length

def check (p : Program) := (evalScript p).isSome

theorem checked : check p = true ↔ evalScript p = some () := by
  rw [check]
  cases evalScript p with
  | none => exact ⟨(fun bad => nomatch bad),(fun bad => nomatch bad)⟩
  | some x => cases x;exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem check_iff : check p = true ↔ Proved p := by
  rw [checked]
  cases p with
  | sequence qs =>
    constructor
    · intro ok
      obtain ⟨_,yes,ok⟩ := unpack ok
      exact ⟨allowed yes,series_iff.mp ok⟩
    · rintro ⟨yes,all⟩
      exact repack (permit yes) (series_iff.mpr all)
  | loop p =>
    constructor
    · intro ok
      obtain ⟨whole,steps⟩ := execute_iff.mp ok
      rw [← whole.length] at steps
      exact ⟨whole,steps⟩
    · rintro ⟨whole,steps⟩
      rw [whole.length] at steps
      exact execute_iff.mpr ⟨whole,steps⟩

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Proved p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {strict src} :
    Pass strict src ↔ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  constructor
  · rintro ⟨ts,p,seen,parsed,ok⟩
    exact ⟨ts,p,seen,parsed,check_iff.mpr ok⟩
  · rintro ⟨ts,p,seen,parsed,ok⟩
    exact ⟨ts,p,seen,parsed,check_iff.mp ok⟩

theorem end_index (ran : Proved (.loop p)) :
    p.xs.length = p.ys.length ∧ test p p.xs.length = false ∧
    ∀ i, i < p.xs.length → PairAt p i := by
  obtain ⟨all,_⟩ := ran
  refine ⟨all.paired.length,?_,?_⟩
  · rw [all.length]; exact all.exit
  · intro i inside
    rw [all.length] at inside
    exact (all.active (Nat.le_of_lt_succ inside)).2.2.1

end JsProof.Test262.StringUnits
