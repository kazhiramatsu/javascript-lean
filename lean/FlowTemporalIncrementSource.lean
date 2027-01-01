import FlowTemporalIncrementDefine

/-!
Allocate the shared spread source once. Define smallestUnit before
constructing the embedded PlainDate, then install relativeTo using
the newly returned identity. Layouts with no spread allocate neither
object and use canonical zeros for both unused identifiers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIncrementComposition
open Objects Objects.Temporal TemporalIncrement
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalOptions (Clean fieldKey)
open Values (Number Text)
open GeneratorMeta (V key)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff deterministic)
open Flow (Runs)
variable {S A : Type} {sys : Machine S} {w t u h : World S} {r : Realm}
  {i j d : ObjectId} {p : TemporalIncrement.Program} {l : Layout} {f : Options.Field}
  {v : Objects.Value} {x : Number} {s : Text} {e : TemporalIncrement.Expr}
  {strict : Bool} {global : Object} {ids : Ids} {xs ys : List TemporalIncrement.Expr}


open TemporalInvalidComposition (construct construct_iff)

def build (r : Realm) : Layout → Code S (ObjectId × ObjectId)
  | .spread s input =>
    (fresh r).bind fun i =>
      seq (define i .smallestUnit (.primitive (.text s))) <|
      (construct r input).bind fun d =>
        seq (define i .relativeTo (.object d)) (.done (i,d))
  | _ => .done (0,0)

def Selected (l : Layout) (i d : ObjectId) : Prop :=
  match l with
  | .spread _ _ => True
  | _ => i = 0 ∧ d = 0

theorem build_iff : Runs sys (build r l) w (i,d) t ↔ Built r w l i d t ∧ Selected l i d := by
  cases l with
  | direct | smallest =>
    constructor
    · intro run
      cases run
      exact ⟨rfl,rfl,rfl⟩
    · rintro ⟨eq,ok⟩
      change i = 0 ∧ d = 0 at ok
      change w = t at eq
      obtain ⟨rfl,rfl⟩ := ok
      cases eq
      exact .done
  | spread s input =>
    rw [build,Runs.bind_iff]
    constructor
    · rintro ⟨idx,init,alloc,last⟩
      obtain ⟨fresh,number,rfl⟩ := fresh_iff.mp alloc
      obtain ⟨a,one,remaining⟩ := seq_iff.mp last
      obtain ⟨date,b,create,endStep⟩ := Runs.bind_iff.mp remaining
      obtain ⟨_,two,done⟩ := seq_iff.mp endStep
      cases done
      exact ⟨⟨a,b,fresh,number,define_iff.mp one,construct_iff.mp create,define_iff.mp two⟩,trivial⟩
    · rintro ⟨⟨a,b,none,number,one,create,two⟩,_⟩
      exact ⟨i,_,fresh_iff.mpr ⟨none,number,rfl⟩,seq_iff.mpr ⟨a,define_iff.mpr one,
        Runs.bind_iff.mpr ⟨d,b,construct_iff.mpr create,seq_iff.mpr ⟨t,define_iff.mpr two,.done⟩⟩⟩⟩

def canonical (l : Layout) (i d : ObjectId) : ObjectId × ObjectId :=
  match l with
  | .spread _ _ => (i,d)
  | _ => (0,0)

theorem build_run (made : Built r w l i d t) : Runs sys (build r l) w (canonical l i d) t := by
  cases l with
  | direct | smallest =>
    change w = t at made
    cases made
    exact .done
  | spread => exact build_iff.mpr ⟨made,trivial⟩

end JsProof.Test262.TemporalIncrementComposition
