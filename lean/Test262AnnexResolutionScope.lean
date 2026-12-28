import Test262AnnexResolutionDeclare

/-!
Declarative catch cell versus mutable global alias. These direct eval calls have the simple-catch exception of Annex B.3.4. Surrounding let bindings and destructuring catch parameters are excluded. The terminal value of an eval with a declaration and no other value-producing statement is undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexResolution
open AnnexEval (V State Form)
open GeneratorMeta (key str repack unpack)

/-- A single catch identifier and a different VariableEnvironment.
No captured body is ever invoked in this grammar. -/
structure Layer where
  caught : V
  outer : State

def run : List Declaration → Layer → Option Layer
  | [],l => some l
  | d::ds,l => do
    let u ← step l.outer d
    run ds {l with outer := u}

inductive Trace : List Declaration → Layer → Layer → Prop
  | nil : Trace [] l l
  | cons : step l.outer d = some u → Trace ds {l with outer := u} t → Trace (d::ds) l t

theorem run_iff {ds s t} : run ds s = some t ↔ Trace ds s t := by
  induction ds generalizing s t with
  | nil =>
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; rfl
  | cons d ds ih =>
    constructor
    · intro h
      rw [run] at h
      obtain ⟨_,ok,h⟩ := unpack h
      exact .cons ok (ih.mp h)
    · intro h
      cases h with
      | cons ok next =>
        rw [run]
        exact repack ok (ih.mpr next)

theorem Trace.still {ds s t} (tr : Trace ds s t) : t.caught = s.caught := by
  induction tr with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem Trace.unique {ds s t u} (a : Trace ds s t) (b : Trace ds s u) : t = u :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

theorem variables {s : Layer} {d}
    (binding : s.outer.globals.own (key "err") = some d) (headers : List Header) :
    Trace (headers.map Declaration.variableName) s s := by
  induction headers with
  | nil => exact .nil
  | cons h _ ih => exact .cons (preserve binding h) ih

def update (s : State) (kind : Kind) :=
  let (i,w) := allocate s.functions kind
  {s with globals := s.globals.put (key "err") (.fresh (.object i)),functions := w}

def afterOrdinary := update caller .ordinary
def afterGenerator := update afterOrdinary .generator
def afterAsync := update afterGenerator .asynchronous
def afterStream := update afterAsync .stream

def calls : List Declaration :=
  [.hoist .ordinary,.hoist .generator,.hoist .asynchronous,.hoist .stream,
    .variableName .statement,.variableName .classic,.variableName .enumerate,.variableName .iterate]

theorem replacements :
    step caller (.hoist .ordinary) = some afterOrdinary ∧
    step afterOrdinary (.hoist .generator) = some afterGenerator ∧
    step afterGenerator (.hoist .asynchronous) = some afterAsync ∧
    step afterAsync (.hoist .stream) = some afterStream := ⟨rfl,rfl,rfl,rfl⟩

def finalId := streamProto + 7

theorem final_binding :
    afterStream.globals.own (key "err") = some (.fresh (.object finalId)) ∧
    (afterStream.functions.role finalId).callable = true ∧
    (afterStream.functions.role finalId).constructible = false ∧
    ∃ fn proto, afterStream.functions.heap.node finalId = some fn ∧
      afterStream.functions.heap.node (streamProto + 6) = some proto ∧
      fn.prototype = some streamParent ∧ proto.prototype = some streamProto ∧
      fn.own (key "name") = some (.data (str "err") false false true) ∧
      fn.own (key "prototype") = some (.data (.object (streamProto + 6)) true false false) :=
  ⟨rfl,rfl,rfl,_,_,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem trace (ex : V) : Trace calls ⟨ex,caller⟩ ⟨ex,afterStream⟩ := by
  obtain ⟨wa,wb,wc,wd⟩ := replacements
  exact .cons wa (.cons wb (.cons wc (.cons wd
    (variables (s := ⟨ex,afterStream⟩) final_binding.1 [.statement,.classic,.enumerate,.iterate]))))

def handling (ds : List Declaration) : TryFlow.Handler State V := fun ex s => do
  let out ← run ds ⟨ex,s⟩
  pure (.normal (some .undef),out.outer)

def thrown : V := .primitive .null

theorem caught_calls (ex : V) :
    TryFlow.Execution .undef (TryFlow.raise ex) (some (handling calls)) none
      caller (.normal (some .undef),afterStream) :=
  TryFlow.caught (x := ex) (t := caller) (e := .normal (some .undef))
    rfl (repack (run_iff.mpr (trace ex)) rfl)

theorem catch_only {ds : List Declaration} {s out ex} :
    TryFlow.Execution .undef (TryFlow.raise ex) (some (handling ds)) none s out ↔
    ∃ t, Trace ds ⟨ex,s⟩ ⟨ex,t⟩ ∧ out = (.normal (some .undef),t) := by
  rw [TryFlow.caught_iff (x := ex) (t := s) rfl]
  constructor
  · rintro ⟨_,ran,rfl⟩
    obtain ⟨⟨e,u⟩,ok,eq⟩ := unpack ran
    cases eq
    have tr := run_iff.mp ok
    have same : e = ex := tr.still
    cases same
    exact ⟨_,tr,rfl⟩
  · rintro ⟨_,tr,rfl⟩
    exact ⟨_,repack (run_iff.mpr tr) rfl,rfl⟩

end JsProof.Test262.AnnexResolution
