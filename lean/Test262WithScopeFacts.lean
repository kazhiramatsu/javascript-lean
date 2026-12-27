import Test262WithScopeBindings

/-!
Call, completion, and observation laws. Every positive missing-name
observation is tied to an unresolvable reference. A swallowed harness
failure would not meet this stronger condition.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScope
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
variable {s t : World} {ctx : Context} {i : ObjectId} {x : String}
  {k : Stack} {b : Stmt} {v : V} {dest : Option Reference}
  {ctor : Bool} {thisId id : ObjectId} {fn : Closure} {m : Machine}

theorem entered (source : s.object ctx x = some i) {cells}
    (ordinary : s.ordinary i = some cells) :
    Step ⟨s,k,.run ctx (.objectScope x b)⟩
      ⟨s.event (.enter i),k,.run ⟨i::ctx.scopes,ctx.receiver⟩ b⟩ :=
  .byRule (repack source (repack ordinary rfl))

theorem ordinary_receiver {obj : Record} (found : s.record i = some obj)
    (ordinary : obj.role = .ordinary) :
    receiver s ⟨x,some i⟩ = some i := by
  refine repack (show (Reference.mk x (some i)).owner = some i from rfl) (repack found ?_)
  rw [ordinary]; rfl

theorem close_captures (s : World) (scope : Chain) (body : Stmt) :
    ProxyWith.find (s.close scope body).1 (s.close scope body).2.functions =
      some ⟨body,scope⟩ := by
  change ProxyWith.find s.next ((s.next,Closure.mk body scope)::s.functions) = _
  rw [ProxyWith.find]
  change (if s.next == s.next then _ else _) = _
  rw [show (s.next == s.next) = true from Nat.beq_refl _]; rfl

theorem call_environment
    (found : ProxyWith.find id s.functions = some fn)
    {self : ObjectId} (pick : allocateThis s thisId ctor = (self,t))
    {u : World} (frame : t.fresh
        {role := .localVars,cells := Cells.reserve [] fn.body.vars} = (i,u)) :
    activate s k dest id thisId ctor = some
      ⟨u.event (.invoke id self ctor),.call dest (if ctor then some self else none)::k,
        .run ⟨i::fn.scopes,self⟩ fn.body⟩ := by
  rw [activate]
  refine repack found ?_
  rw [pick]
  dsimp only
  rw [frame]; rfl

theorem resumed : Step ⟨s,.next ctx b::k,.signal .normal⟩ ⟨s,k,.run ctx b⟩ := .byRule rfl
theorem throw_skips :
    Step ⟨s,.next ctx b::k,.signal (.raised v)⟩ ⟨s,k,.signal (.raised v)⟩ := .byRule rfl
theorem return_skips :
    Step ⟨s,.next ctx b::k,.signal (.returned v)⟩ ⟨s,k,.signal (.returned v)⟩ := .byRule rfl
theorem break_skips : Step ⟨s,.next ctx b::k,.signal .broken⟩ ⟨s,k,.signal .broken⟩ :=
  .byRule rfl

theorem caught_after_unwind
    (frame : s.fresh {role := .caught,cells := [⟨x,v,false⟩]} = (i,t)) :
    Step ⟨s,.handler ctx x b::k,.signal (.raised v)⟩
      ⟨t.event (.caught v),k,.run ⟨i::ctx.scopes,ctx.receiver⟩ b⟩ := by
  apply Step.byRule
  change handle s k ctx x b (.raised v) = _
  rw [handle,frame]; rfl

theorem throw_across_call {created : Option ObjectId} :
    Step ⟨s,.call dest created::k,.signal (.raised v)⟩ ⟨s,k,.signal (.raised v)⟩ :=
  .byRule rfl

theorem new_primitive {p} : callResult (some i) (.primitive p) = .object i := rfl
theorem new_object {j} : callResult (some i) (.object j) = .object j := rfl

theorem structural_edit {loop : Loop} {keys} {obj : Record}
    (found : s.record loop.obj = some obj) (changed : obj.version ≠ loop.version) :
    resumeLoop s k loop keys .normal = none := by
  rw [resumeLoop,found]
  have bad : (obj.version == loop.version) = false := by
    cases h : obj.version == loop.version with
    | false => rfl
    | true => exact False.elim (changed (Nat.eq_of_beq_eq_true h))
  change ((guard (obj.version == loop.version) : Option Unit) >>= _) = _
  rw [bad]; rfl

theorem break_does_not_advance {loop keys} :
    Step ⟨s,.enumerating loop keys::k,.signal .broken⟩ ⟨s,k,.signal .normal⟩ := .byRule rfl

theorem probe_iff : probe s k ctx x = some m ↔
    s.resolve x ctx.scopes = some ⟨x,none⟩ ∧
    m = ⟨s.event (.missing x),k,.signal .normal⟩ := by
  constructor
  · intro hit
    obtain ⟨r,ref,hit⟩ := unpack hit
    obtain ⟨_,absent,hit⟩ := unpack hit
    have h := guarded absent
    cases hit
    refine ⟨?_,rfl⟩
    have exactName : ∀ scope, s.resolve x scope = some r → r.name = x := by
      intro scope
      induction scope with
      | nil => intro eq; cases eq; rfl
      | cons j js ih =>
        rw [World.resolve]
        intro ok
        obtain ⟨obj,_,ok⟩ := unpack ok
        cases yes : (Cells.find obj.cells x).isSome <;> rw [yes] at ok
        · exact ih ok
        · cases ok; rfl
    have id := exactName _ ref
    cases r with
    | mk y owner =>
      change y = x at id
      cases owner with
      | none => cases id; exact ref
      | some => cases h
  · rintro ⟨ref,rfl⟩
    exact repack ref rfl

theorem failed_test {cond : Condition} {v w : V}
    (yes : cond.run s ctx = some (true,v,w)) :
    observe s k ctx cond = none := by rw [observe,yes]; rfl

theorem same_nan :
    strictEqual (.primitive (.number .nan)) (.primitive (.number .nan)) = false ∧
    same s k ctx (.literal (.primitive (.number .nan)))
      (.literal (.primitive (.number .nan))) =
      some ⟨s.event (.check (.primitive (.number .nan)) (.primitive (.number .nan)) false true),
        k,.signal .normal⟩ := ⟨rfl,rfl⟩
end JsProof.Test262.WithScope
