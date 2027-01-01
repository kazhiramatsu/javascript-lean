import JSiteBase
import JPreservation

/-!
JsCommon.v:681–685 and JsPrettyRules.v:3886–3894. Only an object
location can supply a strict caller. The original helper read a slot
even when the returned value was primitive. The answer was false on a
valid heap, but this path used two hidden failed projections.
-/
namespace JsProof.JSCert.Typed.CallerSite
open Concrete Total Total.Heap Invariant
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option backward.match.sparseCases false
set_option Elab.async false

/-- The expression formerly used in JStore.heapOps. -/
def legacy (s x v : T) : T :=
  let code := slot (getObj s v) "object_code_"
  flag (x == text "caller" && code.tag == "Some" && ((code.atN 0).atN 0).atN 0 == yes)

def current (s x v : T) := flag (x == text "caller" && callerStrict (callerCode s v))

theorem dispatched (s x v : T) :
    heapOps "spec_function_get_error_case" [s,x,v] = some (current s x v) := rfl

theorem strict_eq (code : T) :
    callerStrict code =
      (code.tag == "Some" && ((code.atN 0).atN 0).atN 0 == yes) := by
  unfold callerStrict T.atN
  cases a : code.args[0]? with
  | none => rfl
  | some body =>
    simp only [Option.bind_some, Option.getD_some]
    cases b : body.args[0]? with
    | none => rfl
    | some prog =>
      simp only [Option.bind_some, Option.getD_some]
      cases prog.args[0]? <;> rfl

theorem exact_body (b : Bool) (els src : T) :
    callerStrict (present (.node "funcbody_intro" [.node "prog_intro" [flag b,els],src])) = b := by
  cases b <;> rfl

theorem incomplete :
    callerStrict absent = false ∧ callerStrict (.node "Some" []) = false ∧
    callerStrict (present (.node "funcbody_intro" [])) = false ∧
    callerStrict (present (.node "funcbody_intro" [.node "prog_intro" [],units []])) = false :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem nonobject (s x v : T) (h : ∀ i, v ≠ loc i) :
    callerCode s v = absent ∧ current s x v = no := by
  have code : callerCode s v = absent := by
    cases v with
    | val val => cases val with
      | object i => exact False.elim (h i rfl)
      | _ => rfl
    | _ => rfl
  exact ⟨code,by simp [current,code,show callerStrict absent = false from rfl,no]⟩

theorem miss {s v : T} (h : ¬ Bound (s.atN 0) v) :
    getObj s v = .fault "dangling" ∧ slot (getObj s v) "object_code_" = .fault "missing object" ∧
    callerCode s v = absent := by
  have missing : getObj s v = .fault "dangling" := getKey_missing h _
  refine ⟨missing,by rw [missing]; rfl,?_⟩
  have eq := getKey_missing h absent
  cases v with
  | val val => cases val with
    | object i =>
      simp only [callerCode,eq]
      rfl
    | _ => rfl
  | _ => rfl

theorem lookup {s : T} {i : Nat} (live : IsObj (getObj s (loc i))) :
    callerCode s (loc i) = slot (getObj s (loc i)) "object_code_" := by
  obtain ⟨o,c,m,eq,_,_⟩ := live
  have stored : getKey (s.atN 0) (loc i) = .node "object" [.obj o,c,m] := by
    unfold getObj getKey at eq
    unfold getKey
    cases e : (s.atN 0).args.find? (fun p => p.atN 0 == loc i) <;> rw [e] at eq
    · contradiction
    · exact eq
  rw [eq]
  unfold loc at stored ⊢
  simp only [callerCode,stored]
  rfl

/-- StateOK suffices, even for a non-live v. No argument requires the
success of a particular lookup or that the function body be strict. -/
theorem preserved {s : T} (valid : StateOK s) (x v : T) :
    current s x v = legacy s x v ∧ (callerCode s v).ok = true := by
  by_cases has : Bound (s.atN 0) v
  · obtain ⟨n,alloc⟩ := valid.allocation
    obtain ⟨i,rfl⟩ : ∃ i, v = loc i := by
      rcases alloc.objectKeys v has with ⟨i,_,h⟩|⟨t,_,_,h⟩
      · exact ⟨i,h⟩
      · exact ⟨_,h⟩
    have obj := valid.objects _ has
    rw [current,lookup obj.live,strict_eq]
    exact ⟨by simp only [legacy,Bool.and_assoc],slotOK obj.live obj.slots _⟩
  · obtain ⟨_,failed,empty⟩ := miss has
    rw [current,legacy,empty,failed]
    exact ⟨by cases (x == text "caller") <;> rfl,goodAtom _⟩

theorem typed (s : State) (x : E .t_string) (v : E .t_value)
    (hs : StateOK s.val) (hx : Safe x) (hv : Safe v) :
    (F.spec_function_get_error_case_3 s x v).val = legacy s.val x.val v.val ∧
    (callerCode s.val v.val).ok = true := by
  obtain ⟨eq,ok⟩ := preserved hs x.val v.val
  refine ⟨?_,ok⟩
  change op {} "spec_function_get_error_case" [s.val,x.val,v.val] = _
  rw [← eq]
  exact compute_eq r737 (by simp [hs.clean,hx.2,hv.2]) rfl

theorem primitive_miss {s v} (hs : StateOK s) (p : Primitive v) :
    ¬ Bound (s.atN 0) v := by
  intro bound
  obtain ⟨_,alloc⟩ := hs.allocation
  rcases alloc.objectKeys _ bound with ⟨_,_,rfl⟩|⟨_,_,_,rfl⟩ <;> cases p

/-- A malformed object table with a forged key used to confuse the
primitive with a strict function. The repaired branch is independent of
the table for every non-object, including this invalid state. -/
theorem forged :
    ∃ s, s.ok = true ∧ ¬ StateOK s ∧ legacy s (text "caller") undef = yes ∧
      callerCode s undef = absent ∧ current s (text "caller") undef = no := by
  let body := T.node "funcbody_intro" [.node "prog_intro" [yes,nilV],units []]
  let slots := ls [pair (atom "object_code_") (present body)]
  let obj := T.node "object" [.obj {},text "Function",slots]
  let s := frame (ls [pair undef obj]) nilV 1
  exact ⟨s,by simp [s,frame,ls,pair,undef,T.ok,obj,text,units,slots,present,body,yes,flag,
    nilV,atom],fun hs => primitive_miss hs .undef (List.mem_singleton_self _),rfl,rfl,rfl⟩

end JsProof.JSCert.Typed.CallerSite
