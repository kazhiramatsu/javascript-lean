import Test262AsyncPromiseResolveLaunch

/-!
Every successful setup in the assignment language has a trace cut through argument evaluation, invocation, return-value storage and the rest of the synchronous Script. This holds independently of the final host verdict.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseResolve
open PromiseMethod
open Async (bind_some)

variable {s t u : World} {init : Snapshot}

theorem registration {id : Nat} {o : Watch} {i : Inspection}
    (exec : register s id o = some (i,t)) : Segment s t := by
  unfold register at exec
  obtain ⟨⟨_,_⟩,links,h⟩ := bind_some exec
  obtain ⟨_,listen,h⟩ := bind_some h
  have first := (Segment.chain links).trans (Segment.connect listen)
  dsimp only at h
  cases yes : o.helper <;> rw [yes] at h
  · cases h
    exact first
  · obtain ⟨_,report,h⟩ := bind_some h
    cases h
    exact first.trans (Segment.connect report)

theorem prepared {species : Bool} {h : Hooks}
    (exec : prepare s species = some (h,t)) : Segment s t := by
  cases species with
  | false => cases exec; exact Segment.refl s
  | true =>
    unfold prepare at exec
    obtain ⟨thenable,_,exec⟩ := bind_some exec
    cases thenable with
    | promise =>
      obtain ⟨_,_,exec⟩ := bind_some exec
      obtain ⟨v,_,exec⟩ := bind_some exec
      cases v <;> cases exec
      exact Segment.object s
    | _ => cases exec

theorem replaced {enabled : Bool} {h h' : Hooks}
    (exec : replace s h enabled = some (h',t)) : Segment s t := by
  cases enabled with
  | false => cases exec; exact Segment.refl s
  | true =>
    unfold replace at exec
    obtain ⟨thenable,_,exec⟩ := bind_some exec
    cases thenable with
    | promise id =>
      dsimp only at exec
      cases step : s.getThen (.promise id) with
      | callable m =>
        rw [step] at exec
        cases m with
        | custom code =>
          cases code with
          | nil => cases exec
          | cons =>
            obtain ⟨_,_,exec⟩ := bind_some exec
            cases exec
            exact Segment.refl s
        | _ => cases exec
      | _ => rw [step] at exec; cases exec
    | _ => cases exec

theorem checked {expected : Values.Datum} {ok : Bool}
    (exec : assertion s expected = some (ok,t)) : Segment s t := by
  unfold assertion at exec
  obtain ⟨⟨_,w⟩,read,exec⟩ := bind_some exec
  cases exec
  exact (Segment.test read).trans (Segment.check w _)

theorem overridden {custom : Option (List Call)}
    (exec : override s custom = some t) : Segment s t := by
  cases custom with
  | none => cases exec; exact Segment.refl _
  | some => rw [override] at exec; exact Segment.execute exec

theorem previous {before : Option (String × PromiseMethod.Expr)}
    (exec : priorCall s before = some t) : Segment s t := by
  cases before with
  | none => cases exec; exact Segment.refl _
  | some pair =>
    cases pair
    unfold priorCall at exec
    dsimp only at exec
    exact Segment.execute exec

-- An independent cut through the execution, including every effect
-- before the argument and every effect after the result write.
def Cut (s : World) (init : Snapshot) : Prop :=
  ∃ input call r, init.info.receipt = some r ∧ Segment s input ∧
    Assigned input init.info.cap call r ∧ Segment r.written init.world

theorem Cut.segment (h : Cut s init) : Segment s init.world := by
  obtain ⟨_,_,_,_,prior,call,later⟩ := h
  exact (prior.trans call.effects).trans later

theorem Cut.prepend (start : Segment s t) (h : Cut t init) : Cut s init := by
  obtain ⟨input,call,r,read,prior,invoke,later⟩ := h
  exact ⟨input,call,r,read,start.trans prior,invoke,later⟩

theorem immediate_cut {h : Hooks} {name : String} {o : Watch} {expected : Values.Datum}
    {call : Request} {update : Bool}
    (exec : immediateEntry s h name o expected call update = some (.ready init)) :
    Cut s init := by
  unfold immediateEntry at exec
  obtain ⟨r,done,exec⟩ := bind_some exec
  obtain ⟨_,write,exec⟩ := bind_some exec
  obtain ⟨⟨ok,_⟩,test,exec⟩ := bind_some exec
  cases ok with
  | false => cases exec
  | true =>
    obtain ⟨⟨_,_⟩,change,exec⟩ := bind_some exec
    obtain ⟨⟨_,_⟩,listen,exec⟩ := bind_some exec
    cases exec
    exact ⟨s.allocate,call,r,rfl,Segment.allocate s,assign_iff.mp done,
      (((Segment.put write).trans (checked test)).trans (replaced change)).trans
        (registration listen)⟩

theorem deferred_cut {h : Hooks} {name : String} {o : Watch} {expected : Values.Datum}
    {save : List Call} {custom : Option (List Call)} {prior : Option (String × PromiseMethod.Expr)}
    {saved : String} {x : PromiseMethod.Expr}
    (exec : deferredEntry s h name o expected save custom prior saved x = some (.ready init)) :
    Cut s init := by
  unfold deferredEntry at exec
  obtain ⟨_,create,exec⟩ := bind_some exec
  obtain ⟨_,change,exec⟩ := bind_some exec
  obtain ⟨⟨_,_⟩,listen,exec⟩ := bind_some exec
  obtain ⟨w,first,exec⟩ := bind_some exec
  obtain ⟨req,_,exec⟩ := bind_some exec
  obtain ⟨r,done,exec⟩ := bind_some exec
  obtain ⟨⟨ok,_⟩,test,exec⟩ := bind_some exec
  cases ok <;> cases exec
  exact ⟨w,req,r,rfl,(((Segment.execute create).trans (overridden change)).trans
      (registration listen)).trans (previous first),assign_iff.mp done,checked test⟩

def Setup (e : Entry) (init : Snapshot) : Prop :=
  match e with
  | .named _ => init.info.receipt = none ∧ Segment {} init.world
  | .assigned .. => Cut {} init

theorem Setup.segment {e : Entry} (h : Setup e init) : Segment {} init.world := by
  cases e with
  | named => exact h.2
  | assigned => exact Cut.segment h

theorem launched {p : File} (exec : p.launch = some (.ready init)) : Setup p.entry init := by
  unfold File.launch at exec
  obtain ⟨_,setup,exec⟩ := bind_some exec
  obtain ⟨⟨_,_⟩,make,exec⟩ := bind_some exec
  dsimp only at exec
  have begin := (Segment.script setup).trans (prepared make)
  cases entry : p.entry with
  | named code =>
    rw [entry,enter] at exec
    obtain ⟨⟨_,_⟩,newPromise,exec⟩ := bind_some exec
    obtain ⟨⟨_,_⟩,listen,exec⟩ := bind_some exec
    cases exec
    exact ⟨rfl,(begin.trans (Segment.start newPromise)).trans (registration listen)⟩
  | assigned name timing expected o =>
    rw [entry,enter] at exec
    obtain ⟨_,reserve,exec⟩ := bind_some exec
    apply Cut.prepend (begin.trans (Segment.execute reserve))
    cases timing with
    | immediate => exact immediate_cut exec
    | deferred => exact deferred_cut exec

end JsProof.Test262.AsyncPromiseResolve
