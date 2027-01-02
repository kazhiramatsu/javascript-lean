import JModelAsyncMaskQueue

/-!
Thread one heap and one task store through the script. The synchronous
client checks the call count immediately. In the asynchronous client
the lexical count is checked before the first queued callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Masked
open Test262 Flow.Linear
open AsyncWithMask (World Store Form Event heap observations before finalEvents required)
open GeneratorMeta (V num)

abbrev Op := Code (Store × World)

def finish (f : Form) (c : Nat) : Op (List Event) :=
  if f.asynchronous then
    (Cell.right.embed (openQueue f.generator)).bind fun _ =>
    (Cell.left.embed (bump false)).bind fun _ =>
    .read fun pair =>
      let count := Event.checkedCount pair.1.extra.count
      (Cell.right.embed (nextJob f.generator c)).bind fun a =>
      (Cell.right.embed (nextJob f.generator c)).bind fun b => .done [count,a,b]
  else
    let calls := Event.checkedCalls c
    (Cell.left.embed (bump false)).bind fun _ =>
    .read fun pair => .done [calls,.checkedCount pair.1.extra.count]

def after (f : Form) : World := if f.asynchronous then finished f.generator else {}

theorem finish_eq (f : Form) (g : V) (n c : Nat) :
    effect (finish f c) (heap true g none n,{}) =
      some (finalEvents f.asynchronous c (n+1),heap true g none (n+1),after f) := by
  obtain ⟨a,b,k⟩ := f
  cases a <;> cases b <;> rfl

def script (f : Form) (x y : V) (c : Nat) : Op (List Event) :=
  (Cell.left.embed (body f.nested x y)).bind fun seen =>
    (finish f (c+1)).bind fun events =>
      .done (before f.generator ++ seen.map Event.same ++ events)

theorem script_eq (f : Form) (g x y : V) (n c : Nat) :
    effect (script f x y c) (heap true g none n,{}) =
      (AsyncWithMask.execute f g x y n c).map
        (fun log => (log,heap true g none (n+6),after f)) := by
  rw [AsyncWithMask.exact_trace,script,sequence,Cell.embedded]
  change (Option.map _ (effect (body f.nested x y) (heap true g none n)) >>= _) = _
  rw [body_eq]
  dsimp only [Cell.left,Bind.bind,Option.bind,Option.map]
  rw [sequence,finish_eq]
  rfl

def Result {W : Type} (w : W) (p : AsyncWithMask.Program) :=
  AsyncMachine.Ends (Cell.right.embed (script p.form (num 10) (num 20) 0))
    (w,heap true (num 1) none 0,{}) (required p) (w,heap true (num 1) none 6,after p.form)

variable {W : Type} {w : W} {p : AsyncWithMask.Program}

theorem result_iff : Result w p ↔ AsyncWithMask.run p.form = some (required p) := by
  rw [Result,AsyncMachine.preserved,and_iff_right rfl,AsyncMachine.relation,runs_iff,
    script_eq,AsyncWithMask.run]
  cases AsyncWithMask.execute p.form (num 1) (num 10) (num 20) 0 0 <;>
    constructor <;> intro h <;> cases h <;> rfl

theorem file {Q R : Type} {sys : Flow.System W Q R} {asyn : Bool} {src : String} :
    AsyncWithMask.Pass asyn src ↔ Accepted sys w AsyncWithMask.lexAll AsyncWithMask.parse false src
      (fun p => p.form.asynchronous = asyn ∧ Result w p) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,lex,read,kind,run,_⟩
    exact ⟨ts,p,lex,read,kind,result_iff.mpr run⟩
  · rintro ⟨ts,p,lex,read,kind,h⟩
    have run := result_iff.mp h
    exact ⟨ts,p,lex,read,kind,run,AsyncWithMask.equal_observations.mp run⟩

end JsProof.JSCert.Registered.Masked
