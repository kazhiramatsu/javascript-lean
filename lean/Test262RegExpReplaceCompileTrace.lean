import Test262RegExpReplaceCompileEffects

/-! Each extracted match supplies one call. Its compile transition
receives the previous call's current slots. A later edit cannot
insert a new result into the list produced before rendering. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpReplaceCompile
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpRecompile (Machine Parsed runtime)
open RegExpTemplate (text)
open StringMatchIterator (builtinExec)
open RegExpRecompile (method optional allocate allocated Allocated original scope)
open RegExpCallback (Action install)
open RegExpReplace (parameters functional Rendered Extracted Scanned unboxed)
open RegExpSubstitution (budget Applied applyCall applied_iff)
open RegExpLiveCursor (place Placed placed save Saved saved)
open RegExpProtocol (Kind)
open RegExpClosures (localVar write read_back)

inductive Visits (x : Receiver) (e : Edit) (act : Action) (P : Effect) (fn : ObjectId)
    (s : Text) : List ObjectId → World → World → Slots → Slots → Prop where
  | nil : Visits x e act P fn s [] h h table table
  | cons :
      Extracted (installed x act fn).exec budget s.length i h (.normal m,u) →
      P u (parameters s m) t → Edited x.id e u t → Change x.id e u t pre mid →
      Strings.Coerced (installed x act fn).exec.strings t (text e.result) .string
        (installed x act fn).exec.strings.codec.asText (.normal value,v) →
      Visits x e act P fn s rest v w mid post →
      Visits x e act P fn s (i :: rest) h w pre post

theorem visits {pre : Slots} (link : Implements x e act P) (start : pre x.id = some p)
    (done : Rendered (installed x act fn).exec unboxed budget (.function (.object fn))
      s hits a h (.normal output,t)) :
    ∃ post, Visits x e act P fn s hits h t pre post := by
  induction hits generalizing a h pre p with
  | nil =>
    rw [Rendered] at done
    cases done
    exact ⟨_,.nil⟩
  | cons i rest ih =>
    rw [Rendered] at done
    cases done with
    | normal first tail =>
      cases first with
      | normal got rep =>
        cases rep with
        | normal made eq =>
          cases eq
          obtain ⟨u,visit,update,cast⟩ := callback (fn := fn) link
            (RegExpReplace.functional_iff.mpr made)
          obtain ⟨mid,change⟩ := update.modify pre _ start
          obtain ⟨_,_,current⟩ := change.current
          obtain ⟨post,later⟩ := ih current tail
          exact ⟨post,.cons got visit update change cast later⟩

theorem frame (done : Visits x e act P fn s hits h t pre post) (ne : j ≠ x.id) :
    post j = pre j := by
  induction done with
  | nil => rfl
  | cons _ _ _ change _ _ ih => exact ih.trans (change.frame _ ne)

theorem current (done : Visits x e act P fn s hits h t pre post) :
    hits = [] ∧ post = pre ∨
      ∃ rule, RegExpRecompile.language.compile e.pattern (e.flags.getD []) = some rule ∧
        post x.id = some ⟨e.pattern,e.flags.getD [],rule⟩ := by
  induction done with
  | nil => exact .inl ⟨rfl,rfl⟩
  | cons _ _ _ change _ _ ih =>
    apply Or.inr
    cases ih with
    | inr yes => exact yes
    | inl eq => rw [eq.2]; exact change.current

def Ordered (x : Receiver) (e : Edit) (act : Action) (P : Effect) (fn : ObjectId)
    (arg : Objects.Value) (h t : World) (pre post : Slots) :=
  ∃ subject flags before hits after,
    Scanned (installed x act fn).exec (Objects.RegExpMatches.request x.id subject flags)
      ((installed x act fn).budget subject) before (.normal hits,after) ∧
    Visits x e act P fn subject hits after t pre post ∧
    ∃ w value u, Strings.Coerced (installed x act fn).exec.strings h arg .string
      (installed x act fn).exec.strings.codec.asText (.normal subject,w) ∧
      RegExpFlags.Accessed (installed x act fn).exec.getter (installed x act fn).flagsGetter
        (installed x act fn).exec.fuel w x.id Strings.Protocol.flags (.normal value,u) ∧
      Strings.Coerced (installed x act fn).exec.strings u value .string
        (installed x act fn).exec.strings.codec.asText (.normal flags,before)

theorem ordered {pre : Slots} (link : Implements x e act P) (brand : pre x.id = some x.prior)
    (done : Applied (installed x act fn) h (.object x.id) arg (.object fn) (.normal out,t)) :
    ∃ post, Ordered x e act P fn arg h t pre post := by
  obtain ⟨i,s,w,mode,z,f,u,flags,before,hits,after,res,id,cast,prep,get,conv,scan,render,_⟩ :=
    RegExpReplace.success done
  cases id
  have yes : RegExpReplace.callable (installed x act fn) w (.object fn) = true :=
    (RegExpCallback.dispatch (library x) fn act w .undef []).1
  rw [RegExpReplace.Prepared,ite_eq_left yes] at prep
  cases prep
  obtain ⟨post,sequence⟩ := visits link brand render
  exact ⟨post,s,flags,before,hits,after,scan,sequence,w,f,u,cast,get,conv⟩

end JsProof.Test262.RegExpReplaceCompile
