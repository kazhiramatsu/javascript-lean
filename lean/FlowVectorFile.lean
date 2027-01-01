import FlowVectorFailures

/-! Keep the captured arguments instance live through both mapped
calls and the final transfer. Only the designated log and seen fields
are reset between observations. -/
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ApplyVectorComposition
open Objects.FunctionDispatch (Invoke)
open FunctionApplyVectors
open Objects.FunctionSurface (V)
open Flow.Observation (exit)
open FunctionCallVectors (same)
open Objects.Assign (bind_some_iff)
open DescriptorScripts (guard_then)

def Transfer (p : Plan) (h : World) (strict : Bool) (arg token : V) (id : Nat) (t : World) :=
  Applies (searchWith (getSlot p)) 4 (body strict token) h arg argsId (.normal (.object id)) t

theorem transfer_iff {p h strict arg token i t} :
    Transfer p h strict arg token i t ↔
      invoke p h strict arg token = some (.normal (.object i),t) :=
  applies_iff

def Entry (p : Plan) (h : World) (strict : Bool) (e : Expected) (t : World) : Prop :=
  ∃ i, Transfer p (before h) strict (receiver strict) (mark strict) i t ∧
    same t.extra.seen e.receiver = true ∧ matchesFields t t.extra.steps e.log = true ∧
    matchesFields t i e.result = true

theorem entry_iff {p h strict e t} : Entry p h strict e t ↔ row p h strict e = some t := by
  constructor
  · rintro ⟨i,ran,identity,log,res⟩
    refine bind_some_iff.mpr ⟨_,transfer_iff.mp ran,?_⟩
    exact guard_then.mpr ⟨identity,guard_then.mpr ⟨log,guard_then.mpr ⟨res,rfl⟩⟩⟩
  · intro ok
    obtain ⟨out,first,last⟩ := bind_some_iff.mp ok
    obtain ⟨tag,s⟩ := out
    cases tag with
    | normal v =>
      cases v with
      | object i =>
        obtain ⟨identity,more⟩ := guard_then.mp last
        obtain ⟨log,more⟩ := guard_then.mp more
        obtain ⟨res,eq⟩ := guard_then.mp more
        cases eq
        exact ⟨i,transfer_iff.mpr first,identity,log,res⟩
      | _ => cases last
    | _ => cases last

def Completed (r : Rows) (u : World) : Prop :=
  ∃ h s t j, install r.plan = some h ∧ Entry r.plan h false r.first s ∧
    Entry r.plan s true r.second t ∧ Transfer r.plan t true r.last nan j u ∧
    same u.extra.seen r.expected = true

theorem completed_iff {r u} : Completed r u ↔ finish r = some u := by
  unfold finish
  constructor
  · rintro ⟨h,s,t,i,made,a,b,c,eq⟩
    refine bind_some_iff.mpr ⟨_,made,bind_some_iff.mpr ⟨_,entry_iff.mp a,
      bind_some_iff.mpr ⟨_,entry_iff.mp b,bind_some_iff.mpr ⟨_,transfer_iff.mp c,?_⟩⟩⟩⟩
    exact guard_then.mpr ⟨eq,rfl⟩
  · intro ok
    obtain ⟨h,made,more⟩ := bind_some_iff.mp ok
    obtain ⟨s,a,more⟩ := bind_some_iff.mp more
    obtain ⟨t,b,more⟩ := bind_some_iff.mp more
    obtain ⟨out,c,rest⟩ := bind_some_iff.mp more
    obtain ⟨tag,w⟩ := out
    cases tag with
    | normal v =>
      cases v with
      | object j =>
        obtain ⟨eq,last⟩ := guard_then.mp rest
        cases last
        exact ⟨h,s,t,j,made,entry_iff.mpr a,entry_iff.mpr b,transfer_iff.mpr c,eq⟩
      | _ => cases rest
    | _ => cases rest

def Accepted (p : FunctionApplyVectors.Program) (t : World) :=
  Failures p.failures ∧ (∃ s, Ready p.scope s) ∧
  (∃ a, Coerced p.direct a) ∧ (∃ b, Coerced p.fallback b) ∧ Completed p.maps t

variable {p : FunctionApplyVectors.Program}

theorem check_iff : (∃ t, Accepted p t) ↔ FunctionApplyVectors.check p = true := by
  rw [FunctionApplyVectors.check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true,ForwardComposition.exists_iff,ForwardComposition.exists_iff]
  constructor
  · rintro ⟨t,fail,⟨s,scope⟩,a,b,done⟩
    exact ⟨⟨⟨⟨failures_iff.mp fail,⟨s,ready_iff.mp scope⟩⟩,coerced_iff.mp a⟩,coerced_iff.mp b⟩,
      ⟨t,completed_iff.mp done⟩⟩
  · rintro ⟨⟨⟨⟨fail,⟨s,scope⟩⟩,a⟩,b⟩,⟨t,done⟩⟩
    exact ⟨t,failures_iff.mpr fail,⟨s,ready_iff.mpr scope⟩,coerced_iff.mpr a,coerced_iff.mpr b,
      completed_iff.mpr done⟩

def Pass (strict : Bool) (src : String) :=
  ∃ ts p t, strict = false ∧ LexedWith FunctionApplyVectors.lexAll strict src ts ∧
    FunctionApplyVectors.parse ts = some p ∧ Accepted p t

theorem sound {strict src} (ok : Pass strict src) : FunctionApplyVectors.Pass strict src := by
  obtain ⟨ts,p,t,mode,lex,parsed,ran⟩ := ok
  exact ⟨ts,p,mode,lex,parsed,FunctionApplyVectors.verified (check_iff.mp ⟨t,ran⟩)⟩

theorem pass {src header body : String} {ts : Runtime.Tokens}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : FunctionApplyVectors.lexAll body = .ok ts)
    (parsed : FunctionApplyVectors.parse ts = some p)
    (ok : FunctionApplyVectors.check p = true) : Pass false (script false src) := by
  obtain ⟨t,ran⟩ := check_iff.mpr ok
  exact ⟨ts,p,t,rfl,lexedWith _ joined comment lex false,parsed,ran⟩

end JsProof.Test262.ApplyVectorComposition
