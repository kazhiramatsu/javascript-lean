import FlowTemporalMatrixDate

/-!
Statement code for the three syntactic forms admitted by the matrix
reader. Conditions on arbitrary syntax trees remain explicit until the
source restriction is proved.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMatrixComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host)
open TemporalMatrix (Entry Case Row Slot Message)
open TopLevel (Env)
open TemporalDense
variable {S α β : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {k : Nat} {v : V} {vs xs ys acc : List V}
  {r : Host} {strict : Bool} {c : Context} {p : TemporalMatrix.Program}
  {e f g : Env} {s : Slot} {msg : Message} {target : Object}

open TemporalMove (cal policy Statement Effect Executes)
open TemporalMatrix (allowed)
open GeneratorMeta (str)
variable {stmt : Statement} {ds rs : List Statement}

def statement (strict : Bool) (r : Host) (c : Context) (e f : Env) : Statement → Plan S
  | .calendar => check fun _ _ => Initialize strict e cal (str c.p.system.name) f
  | .options => capture fun w _ =>
    let i := w.heap.nodes.length
    after (push (TemporalMerge.options r.prior.base) i)
      fun t _ => TemporalMerge.OptionAt r.prior.base t i ∧ Initialize strict e policy (.object i) f
  | .date k x => choose fun i => choose fun v =>
      after (date strict r c e x i v) fun _ _ => Initialize strict e k (.object i) f
  | _ => abort

theorem statement_iff (domain : allowed stmt) :
    Pass (statement strict r c e f stmt) w a t b ↔ Effect strict r.prior c e w a f t b stmt := by
  cases stmt with
  | calendar => rw [statement,check_iff,initialize_iff,Effect]
  | options =>
    rw [statement,capture_iff]
    dsimp only
    rw [after_iff,push_iff,initialize_iff,Effect]
    exact ⟨fun ⟨⟨_,state,eq⟩,opts,init⟩ => ⟨state,eq,opts,init⟩,
      fun ⟨state,eq,opts,init⟩ => ⟨⟨rfl,state,eq⟩,opts,init⟩⟩
  | date =>
    rw [statement,choose_iff,Effect]
    exact exists_congr fun _ => choose_iff.trans <| exists_congr fun _ =>
      after_iff.trans (and_congr date_iff initialize_iff)
  | duration | inspect | normal | rejected | roundTrip => contradiction

def setup (strict : Bool) (r : Host) (c : Context) : Env → List Statement → Env → Plan S
  | e,[],f => check fun _ _ => f = e
  | e,x::xs,f => choose fun g => seq (statement strict r c e g x) (setup strict r c g xs f)

theorem setup_iff (domain : ds.all allowed) :
    Pass (setup strict r c e ds f) w a t b ↔ Executes strict r.prior c e w a ds f t b := by
  induction ds generalizing e w a with
  | nil =>
    rw [setup,check_iff]
    constructor
    · rintro ⟨rfl,rfl,rfl⟩; exact .done
    · intro h; cases h; exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp domain
    rw [setup,choose_iff]
    constructor
    · rintro ⟨g,steps⟩
      obtain ⟨m,l,ran,last⟩ := seq_iff.mp steps
      exact .next ((statement_iff one).mp ran) ((ih rest).mp last)
    · intro h
      cases h with
      | next ran last => exact ⟨_,seq_iff.mpr ⟨_,_,(statement_iff one).mpr ran,(ih rest).mpr last⟩⟩

theorem setup_append :
    Pass (setup strict r c e (ds ++ rs) f) w a t b ↔
      ∃ g m l, Pass (setup strict r c e ds g) w a m l ∧ Pass (setup strict r c g rs f) m l t b := by
  induction ds generalizing w a e with
  | nil =>
    rw [List.nil_append]
    constructor
    · exact fun ran => ⟨_,_,_,check_iff.mpr ⟨rfl,rfl,rfl⟩,ran⟩
    · rintro ⟨g,m,l,first,rest⟩
      rw [setup,check_iff] at first
      obtain ⟨rfl,rfl,rfl⟩ := first
      exact rest
  | cons x xs ih =>
    rw [List.cons_append,setup,choose_iff]
    constructor
    · rintro ⟨g,ran⟩
      obtain ⟨m,l,one,rest⟩ := seq_iff.mp ran
      obtain ⟨h,u,z,pre,post⟩ := ih.mp rest
      exact ⟨h,u,z,choose_iff.mpr ⟨g,seq_iff.mpr ⟨m,l,one,pre⟩⟩,post⟩
    · rintro ⟨h,u,z,pre,post⟩
      obtain ⟨g,ran⟩ := choose_iff.mp pre
      obtain ⟨m,l,one,rest⟩ := seq_iff.mp ran
      exact ⟨g,seq_iff.mpr ⟨m,l,one,ih.mpr ⟨h,u,z,rest,post⟩⟩⟩

end JsProof.Test262.TemporalMatrixComposition
