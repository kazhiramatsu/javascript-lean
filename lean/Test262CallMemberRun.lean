import Test262CallMemberOrder

/-!
Validate the TypeError and the exact sequence of member reads, user calls and writes in the heap saved by the abrupt completion. The subsequent caller observations read this heap and only this heap. The unreachable explicit throw is not treated as evidence for the TypeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallMember
open Values (Text Datum)
open Objects (Key ObjectId Heap Descriptor Object Outcome)
open Objects.CallSequence (Argument Action Target dispatch reference member single)
open GeneratorMeta (num str key ascii fn unpack repack)
open LiteralMethod (Probe fresh globalId)

def access (i : ObjectId) (enabled : Bool) : List Event :=
  [.reference i (key "bar")] ++
    if enabled then [.getter i,.updated i (key "barGetter")] else []

def argEvents (i : ObjectId) : Input → List Event
  | .foo => [.argument,.reference globalId (key "foo"),.callFoo,.updated globalId (key "fooCalled")]
  | .getter _ => .argument :: access i true

def expected (p : Program) (h : Store) : List Event :=
  let i := h.extra.obj.getD globalId
  let direct := if p.direct.isSome then [Event.direct] else []
  let args := argEvents i p.request.arg
  direct ++ match p.request.site with
  | .outer => access globalId false ++ args
  | .nested => access i false
  | .base => access i p.accessor.isSome ++ args
  | .missing => .reference i (key "foo") :: args

def actual (h : Store) (id : ObjectId) (name : String) : Option V := do
  let (.normal v,t) ← Objects.get blocked h id (key name) (.object id) (h.nodes.length+1) | none
  guard t.extra.valid
  pure v

theorem dataRead {h i name v} (ok : actual h i name = some v) :
    ∃ u, Objects.Get blocked h i (key name) (.object i) (h.nodes.length+1) (.normal v,u) ∧
      u.extra.valid = true := by
  obtain ⟨⟨ans,u⟩,get,ok⟩ := unpack ok
  cases ans with
  | normal _ =>
    obtain ⟨_,good,ok⟩ := unpack ok
    cases ok
    exact ⟨u,Objects.get_iff.mpr get,GeneratorMeta.guarded good⟩
  | _ => cases ok

def value : Option Bool → V
  | some b => bit b
  | none => .undef

def probes (p : Program) (h : Store) : Option (List Probe) := do
  let first ← match p.called with
    | none => some []
    | some b => do pure [Probe.same (← actual h globalId "fooCalled") (bit b)]
  let last ← match p.marks with
    | none => some []
    | some (g,s) => do
      let i ← h.extra.obj
      let x ← actual h i "barGetter"
      let y ← actual h i "barSetter"
      pure [Probe.same x (value g),.same y (value s)]
  pure (.throws .typeError :: first ++ last)

def post (p : Program) (h t : Store) : Bool :=
  t.extra.valid && decide (t.extra.trace = expected p h)

def run (strict : Bool) (p : Program) : Option Store := do
  let h ← start strict p
  let (.typeError,t) ← evaluateCall strict p.request h | none
  guard (post p h t)
  let obs ← probes p t
  guard (LiteralMethod.matchesAll obs)
  pure t

def Runs (strict : Bool) (p : Program) (t : Store) :=
  ∃ h obs, start strict p = some h ∧ evaluateCall strict p.request h = some (.typeError,t) ∧
    t.extra.valid = true ∧ t.extra.trace = expected p h ∧ probes p t = some obs ∧
    ∀ probe ∈ obs, Probe.Holds probe

theorem run_iff {strict p t} : run strict p = some t ↔ Runs strict p t := by
  constructor
  · intro ok
    obtain ⟨h,ready,ok⟩ := unpack ok
    obtain ⟨⟨ans,u⟩,done,ok⟩ := unpack ok
    cases ans with
    | typeError =>
      obtain ⟨_,good,ok⟩ := unpack ok
      obtain ⟨obs,after,ok⟩ := unpack ok
      obtain ⟨_,all,ok⟩ := unpack ok
      cases ok
      have test := (Bool.and_eq_true ..).mp (GeneratorMeta.guarded good)
      exact ⟨h,obs,ready,done,test.1,of_decide_eq_true test.2,after,
        LiteralMethod.every.mp (GeneratorMeta.guarded all)⟩
    | _ => cases ok
  · rintro ⟨h,obs,ready,done,valid,trace,after,all⟩
    have test : post p h t = true :=
      (Bool.and_eq_true ..).mpr ⟨valid,decide_eq_true trace⟩
    have comparisons := LiteralMethod.every.mpr all
    exact repack ready (repack done (repack
      (show guard (post p h t = true) = some () by rw [test]; rfl)
      (repack after (repack
        (show guard (LiteralMethod.matchesAll obs = true) = some () by rw [comparisons]; rfl) rfl))))

theorem dispatchResult {strict p t} (ok : Runs strict p t) :
    ∃ h, start strict p = some h ∧
      Objects.CallSequence.Dispatched ops h (target strict p.request.site)
        [single (evaluate p.request.arg)] (.typeError,t) ∧ t.extra.trace = expected p h := by
  obtain ⟨h,_,before,after,_,trace,_⟩ := ok
  exact ⟨h,before,selected after,trace⟩

theorem nested {strict p t} (ok : Runs strict p t) (site : p.request.site = .nested)
    (literal : p.direct = none) :
    ∃ i, t.extra.trace = [.reference i (key "bar")] := by
  obtain ⟨h,_,_,trace⟩ := dispatchResult ok
  rw [expected,site,literal] at trace
  exact ⟨h.extra.obj.getD globalId,trace⟩

theorem ordered {strict p t n} (ok : Runs strict p t) (site : p.request.site = .base)
    (foo : p.request.arg = .foo) (descriptor : p.accessor = some n) (literal : p.direct = none) :
    ∃ i, t.extra.trace = [.reference i (key "bar"),.getter i,.updated i (key "barGetter"),
      .argument,.reference globalId (key "foo"),.callFoo,.updated globalId (key "fooCalled")] := by
  obtain ⟨h,_,_,trace⟩ := dispatchResult ok
  rw [expected,site,literal,descriptor,foo] at trace
  exact ⟨h.extra.obj.getD globalId,trace⟩

end JsProof.Test262.CallMember
