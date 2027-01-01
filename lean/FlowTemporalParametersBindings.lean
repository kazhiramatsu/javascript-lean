import FlowTemporalParametersScope

/-!
Check the TDZ before initializing one constant and read it back when
the helper receives it by name. Show directly that the previous cells
retain both their values and writability, and the global object is
never replaced.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalParametersComposition
open Objects Objects.Temporal TemporalParameters
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalHelpers (Helper)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalNewRequired (Home)
open TemporalRelations (Pending)
open TopLevel (Goal Env)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S A B : Type} {sys : Machine S} {w u t : World S} {e b c : Env} {s : Seed}
  {g : Goal} {h : Helper} {r : Realm} {err : TypeErrorInfo} {strict : Bool}
  {v : Payload} {i j : ObjectId} {x : Row} {k : Key} {ks : List Key} {a : V} {vs : List V}
  {xs ys : List Row} {p : TemporalParameters.Program} {global : Object} {terms : Terms}


theorem write_keeps (write : e.initialize k a = some b) : Keeps e b ∧ b.target = e.target := by
  unfold Env.initialize at write
  cases found : TopLevel.find k e.locals with
  | none => rw [found] at write; cases write
  | some cell =>
    obtain ⟨value,writable⟩ := cell
    rw [found] at write
    cases value with
    | some => cases write
    | none =>
      cases write
      refine ⟨?_,rfl⟩
      intro q z prior
      have ne : k ≠ q := by
        intro eq
        subst q
        unfold Bound TemporalDay.found at prior
        rw [found] at prior
        cases prior
      exact (TopLevel.find_other _ ne _).trans prior

def startCell (g : Goal) (e : Env) (k : Key) (a : V) : Code S Env :=
  seq (ensure (e.read g k).isNone) <|
    (pick (e.initialize k a)).bind fun b =>
      seq (ensure (decide (TemporalDay.found b k = some ⟨some a,false⟩))) (.done b)

theorem startCell_iff : Runs sys (startCell g e k a) w b t ↔ Init g e k a b ∧ w = t := by
  rw [startCell,test_step,Option.isNone_iff_eq_none,inspected_step pick_iff]
  constructor
  · rintro ⟨tdz,env,changed,post⟩
    rw [test_step,decide_eq_true_eq] at post
    obtain ⟨read,done⟩ := post
    cases done
    exact ⟨⟨tdz,changed,read,(write_keeps changed).1,(write_keeps changed).2⟩,rfl⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨ok.uninitialized,_,ok.write,test_step.mpr ⟨decide_eq_true ok.get,.done⟩⟩

def receive (g : Goal) (e : Env) (i : ObjectId) : Option String → Code S Env
  | none => .done e
  | some name =>
    (startCell g e (key name) (.object i)).bind fun b =>
      seq (ensure (decide (b.read g (key name) = some (.object i)))) (.done b)

theorem receive_iff {name : Option String} :
    Runs sys (receive g e i name) w b t ↔ Receive g e i name b ∧ w = t := by
  cases name with
  | none =>
    constructor
    · intro run; cases run; exact ⟨.direct,rfl⟩
    · rintro ⟨ok,rfl⟩; cases ok; exact .done
  | some name =>
    rw [receive,inspected_step startCell_iff]
    constructor
    · rintro ⟨mid,write,post⟩
      rw [test_step,decide_eq_true_eq] at post
      obtain ⟨read,done⟩ := post
      cases done
      exact ⟨.bound write read,rfl⟩
    · rintro ⟨ok,rfl⟩
      cases ok with
      | bound write read => exact ⟨_,write,test_step.mpr ⟨decide_eq_true read,.done⟩⟩

theorem received {name : Option String} (ok : Receive g e i name b) :
    Keeps e b ∧ b.target = e.target := by
  cases ok with
  | direct => exact ⟨fun _ _ h => h,rfl⟩
  | bound init _ => exact ⟨init.prior,init.target⟩

end JsProof.Test262.TemporalParametersComposition
