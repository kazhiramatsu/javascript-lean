import JFlowArithmeticTree

/-!
Local scalar inputs. Unlike an effectful replacement valid in every
world, a read is only required at the given function entry. Every
finite completion of this fragment preserves both input states.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Environment
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree
variable {sys : Machine} {m : Module} {s t : World} {h u : BinaryScript.World}
  {p q : Action Val} {f g : Computation} {x y : Val}
  {k : Val → Action Val} {j : Val → Computation}

inductive Stable (sys : Machine) (s : World) (h : BinaryScript.World)
    (p : Action Val) (f : Computation) : Prop where
  | value {v : Val} (sc : Scalar v) (run : Runs sys p s (.ok v) s)
      (observed : f h = some (.ok v,h))
  | abrupt {err : BinaryScript.Fault} (run : Runs sys p s (.error (fault err)) s)
      (observed : f h = some (.error err,h))
  | missing (blocked : ∀ r last, ¬ Runs sys p s r last) (noResult : f h = none)

theorem Stable.exact (ok : Stable sys s h p f) (r : Reply) (t : World) :
    Runs sys p s r t ↔ t = s ∧ ∃ c, f h = some (c,h) ∧ reply c = r := by
  cases ok with
  | value sc run eq | abrupt run eq =>
    rw [eq]
    constructor
    · intro actual
      obtain ⟨rfl,rfl⟩ := run.deterministic actual
      exact ⟨rfl,_,rfl,rfl⟩
    · rintro ⟨rfl,c,yes,rfl⟩
      cases yes
      exact run
  | missing blocked none =>
    rw [none]
    exact ⟨fun run => False.elim (blocked _ _ run),fun ⟨_,_,bad,_⟩ => by cases bad⟩

theorem Stable.replay (ok : Stable sys s h p f) {c : Comma.Result} (hit : f h = some (c,u)) :
    u = h ∧ Runs sys p s (reply c) s := by
  cases ok with
  | value sc run eq | abrupt run eq => rw [eq] at hit; cases hit; exact ⟨rfl,run⟩
  | missing _ none => rw [none] at hit; cases hit

theorem Stable.rewrite (before : Stable sys s h p f)
    (equivalent : ∀ r last, Runs sys q s r last ↔ Runs sys p s r last)
    (same : g h = f h) : Stable sys s h q g := by
  cases before with
  | value sc run eq => exact .value sc ((equivalent _ _).mpr run) (same.trans eq)
  | abrupt run eq => exact .abrupt ((equivalent _ _).mpr run) (same.trans eq)
  | missing blocked none =>
    exact .missing (fun _ _ run => blocked _ _ ((equivalent _ _).mp run)) (same.trans none)

theorem Stable.bind (first : Stable sys s h p f)
    (next : ∀ v, Scalar v → Stable sys s h (k v) (j v)) :
    Stable sys s h (Act.bind p k) (fun w => BinaryScript.forward (f w) j) := by
  cases first with
  | missing absent none =>
    refine .missing (fun _ _ run => ?_) (by rw [none]; rfl)
    obtain ⟨_,_,bad,_⟩ := Runs.bind_iff.mp run
    exact absent _ _ bad
  | abrupt run eq =>
    exact .abrupt (run.bind .done) (by rw [eq]; rfl)
  | value sc run eq =>
    cases next _ sc with
    | value sc' right eq' => exact .value sc' (run.thenDo right) (by rw [eq]; exact eq')
    | abrupt right eq' => exact .abrupt (run.thenDo right) (by rw [eq]; exact eq')
    | missing absent none =>
      refine .missing (fun _ _ actual => ?_) (by rw [eq]; exact none)
      obtain ⟨_,_,left,right⟩ := Runs.bind_iff.mp actual
      obtain ⟨rfl,rfl⟩ := run.deterministic left
      exact absent _ _ right

variable {a b : Flow.Expr} {e z : BinaryScript.Expr} {op : Binary}
  {code : Objects.Compound.Binary} {tag : BinaryScript.Unary} {un : Unary}

theorem read {name : String} (numeric : Scalar x) (input : Module.lookup m s name = some x)
    (profile : BinaryScript.lookup h name = some x) :
    Stable sys s h (eval m (.ident name)) (BinaryScript.evaluate true (.name name)) := by
  apply Stable.value numeric (Runs.localValue input)
  rw [BinaryScript.evaluate,BinaryScript.reference,profile]
  rfl

theorem primitive (pair : SourceConversion.Operator op code) (left : Scalar x) (right : Scalar y) :
    Stable sys s h (SourceConversion.binaryOp m op x y)
      (fun w => BinaryScript.calculate code w x y) := by
  have rel := Arithmetic.calculation pair h left right
  cases result : BinaryScript.calculate code h x y with
  | none =>
    rw [result,Option.map_none] at rel
    refine .missing (fun _ _ ran => ?_) result
    obtain ⟨eq,_⟩ := (Arithmetic.source pair left right).mp ran
    rw [eq] at rel
    cases rel
  | some pair' =>
    obtain ⟨c,w⟩ := pair'
    rw [result,Option.map_some] at rel
    obtain ⟨r,ok,eq⟩ := Objects.Assign.map_some rel.symm
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have ran := (Arithmetic.source (sys := sys) (m := m) (s := s) pair left right).mpr ⟨ok,rfl⟩
    cases c with
    | ok v => exact .value (Arithmetic.result_scalar pair left right ok) ran result
    | error err => exact .abrupt ran result

theorem prefix_result (pair : Prefix un tag) (sc : Scalar x) :
    Stable sys s h (SourceConversion.unaryOp m un x) (BinaryScript.unary tag x) := by
  obtain ⟨r,eq,out,scalar⟩ := prefix_value m pair sc
  rw [eq]
  cases r with
  | ok v => exact .value (scalar v rfl) .done (out h)
  | error err => exact .abrupt .done (out h)

theorem unary (pair : Prefix un tag)
    (body : Stable sys s h (eval m a) (BinaryScript.evaluate true e)) :
    Stable sys s h (eval m (.unary un a)) (BinaryScript.evaluate true (.unary tag e)) := by
  have step := Stable.bind (k := SourceConversion.unaryOp m un) (j := BinaryScript.unary tag)
    body (fun _ sc => prefix_result pair sc)
  apply step.rewrite _ (prefix_forward pair e h)
  intro r t
  rw [eval,evaluate,Runs.force_bind_iff]
  exact Iff.rfl

theorem arithmetic (pair : SourceConversion.Operator op code)
    (left : Stable sys s h (eval m a) (BinaryScript.evaluate true e))
    (right : Stable sys s h (eval m b) (BinaryScript.evaluate true z)) :
    Stable sys s h (eval m (.binary op a b))
      (BinaryScript.evaluate true (.binary (.numeric code) e z)) := by
  have step (v : Val) (sc : Scalar v) :
      Stable sys s h (combine m op v (eval m b))
        (fun w => BinaryScript.forward (BinaryScript.evaluate true z w)
          (fun y u => BinaryScript.calculate code u v y)) := by
    rw [combine,pair.eager v]
    exact Stable.bind right (fun _ other => primitive pair sc other)
  have both := Stable.bind left step
  refine both.rewrite ?_ ?_
  · intro r last
    rw [eval,evaluate,Runs.force_bind_iff]
    exact Iff.rfl
  · rw [BinaryScript.evaluate]
    rfl

theorem choice (isAnd : Bool)
    (left : Stable sys s h (eval m a) (BinaryScript.evaluate true e))
    (right : Stable sys s h (eval m b) (BinaryScript.evaluate true z)) :
    Stable sys s h (eval m (.binary (if isAnd then .andOp else .orOp) a b))
      (BinaryScript.evaluate true (.binary (if isAnd then .and else .or) e z)) := by
  let op : Binary := if isAnd then .andOp else .orOp
  let more : Val → Computation := fun v w =>
    if isAnd then
      if ObjectBox.truth v then BinaryScript.evaluate true z w else BinaryScript.done w v
    else
      if ObjectBox.truth v then BinaryScript.done w v else BinaryScript.evaluate true z w
  have step (v : Val) (sc : Scalar v) :
      Stable sys s h (combine m op v (eval m b)) (more v) := by
    have keep : Stable sys s h (Act.pure v) (fun w => BinaryScript.done w v) :=
      .value sc .done rfl
    by_cases take : ObjectBox.truth v = isAnd
    · refine right.rewrite ?_ ?_
      · intro r t
        unfold op
        cases isAnd <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
          rw [combine,shortCircuit,Comma.truth,take] <;> exact Iff.rfl
      · unfold more
        rw [take]
        cases isAnd <;> rfl
    · have skip : ObjectBox.truth v = !isAnd := by
        cases eq : ObjectBox.truth v <;> cases isAnd <;> first | rfl | exact False.elim (take eq)
      refine keep.rewrite ?_ ?_
      · intro r t
        unfold op
        cases isAnd <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
          rw [combine,shortCircuit,Comma.truth,skip] <;> exact Iff.rfl
      · unfold more
        rw [skip]
        cases isAnd <;> rfl
  refine (Stable.bind left step).rewrite ?_ ?_
  · intro r last
    rw [eval,evaluate,Runs.force_bind_iff]
    exact Iff.rfl
  · rw [BinaryScript.evaluate]
    cases isAnd <;> rfl

variable {I : Type} {name : I → String}

def Bound (m : Module) (s : World) (h : BinaryScript.World) (key : String) : Prop :=
  ∃ v, Scalar v ∧ Module.lookup m s key = some v ∧ BinaryScript.lookup h key = some v

/-- Only names that actually occur in the formula require a binding. -/
def Inputs (m : Module) (s : World) (h : BinaryScript.World) (name : I → String) :
    ArithmeticTree.Formula I Empty → Prop
  | .constant .. => True
  | .arg i => Bound m s h (name i)
  | .parens a | .prefixOp _ a => Inputs m s h name a
  | .arithmetic _ a b | .choice _ a b => Inputs m s h name a ∧ Inputs m s h name b
  | .before j _ => Empty.elim j

def source (name : I → String) (term : ArithmeticTree.Formula I Empty) : Flow.Expr :=
  term.moduleExpr (fun i => .ident (name i)) Empty.elim

def replay (name : I → String) (term : ArithmeticTree.Formula I Empty) : BinaryScript.Expr :=
  term.profileExpr (fun i => .name (name i)) Empty.elim

theorem program (term : ArithmeticTree.Formula I Empty) (ready : Inputs m s h name term) :
    Stable sys s h (eval m (source name term)) (BinaryScript.evaluate true (replay name term)) := by
  induction term with
  | constant v sc => exact .value sc .done rfl
  | arg i =>
    obtain ⟨_,sc,input,profile⟩ := ready
    exact read sc input profile
  | parens _ body => exact body ready
  | before j => cases j
  | prefixOp pair _ ih => exact unary pair (ih ready)
  | arithmetic pair _ _ l r => exact arithmetic pair (l ready.1) (r ready.2)
  | choice k _ _ l r => exact choice k (l ready.1) (r ready.2)

/-- All inputs are quantified at entry. No assumption about a read in an
unrelated heap or about the existence of a successful run is required. -/
theorem execution (term : ArithmeticTree.Formula I Empty) (ready : Inputs m s h name term) (r : Reply) (t : World) :
    Runs sys (eval m (source name term)) s r t ↔
      t = s ∧ ∃ c, VM.Trace BinaryComposition.expansion
        (VM.start (BinaryComposition.expr true (replay name term)) h)
        (VM.start (.done c) h) ∧ reply c = r := by
  rw [(program term ready).exact]
  exact and_congr_right fun _ => exists_congr fun _ =>
    and_congr BinaryComposition.expr_trace.symm Iff.rfl

theorem preserves (term : ArithmeticTree.Formula I Empty) (ready : Inputs m s h name term) {c : Comma.Result}
    (run : VM.Trace BinaryComposition.expansion
      (VM.start (BinaryComposition.expr true (replay name term)) h)
      (VM.start (.done c) u)) : u = h ∧ Runs sys (eval m (source name term)) s (reply c) s :=
  (program term ready).replay (BinaryComposition.expr_trace.mp run)

end JsProof.JSCert.FlowBridge.Environment
