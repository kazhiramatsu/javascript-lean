import Test262SymbolMethodCall

/-! Explicit Function.prototype.call leaves the receiver unchanged.
Direct member syntax only uses inherited members on supported branded
receivers. String(symbol) takes the special primitive branch, whereas
String(Object(symbol)) reaches ToString on a symbol and throws. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SymbolMethod
open SymbolPrototype
open SymbolRegistryScript (State V Output Entry)

def conversion (pool : Symbols.Pool) : Objects.Conversion.Operations Slots where
  get h i k := Objects.get (getterCall pool) h i k (.object i) 2
  callable _ fn := decide (fn = .object Member.toPrimitive.id)
  call h fn x args := if fn = .object Member.toPrimitive.id then
    some (SymbolPrototype.call pool h .toPrimitive x args,h) else none

theorem primitive_of_wrapper (pool : Symbols.Pool) (i : Objects.SymbolId)
    (hint : Option Objects.Conversion.Hint) :
    Objects.Conversion.Exotic.Converts (conversion pool) Symbols.Constant.toPrimitive.id
      (withBox i) hint (.object wrapperId) (.normal (.symbol i),withBox i) :=
  Objects.Conversion.Exotic.run_iff.mp rfl

def prototypeTest (id : Objects.SymbolId) : Bool :=
  match Objects.Lineage.objectGet realm initial (.symbol id) with
  | some (.normal parent,_) => Properties.same parent (.object protoId)
  | _ => false

theorem prototype_test (id : Objects.SymbolId) : prototypeTest id = true := by
  rw [prototypeTest,lineage];rfl

inductive Action where
  | explicit (m : Member)
  | inherited (m : Member)
  | stringify
  | ownsDescription
  deriving Repr, Lean.ToExpr

def perform (s : State) (x : V) : Action → Option Output
  | .explicit m => invoke s m x
  | .inherited m => if (brand x).isSome then invoke s m x else none
  | .stringify =>
    match x with
    | .token _ => invoke s .toString x
    | .wrapped _ => some (.error .typeError,s)
    | _ => none
  | .ownsDescription =>
    if (brand x).isSome then
      some (.ok (.primitive (.flag (wrapper.own Member.description.key).isSome)),s)
    else none

inductive Probe where
  | value (arg : SymbolRegistryScript.Expr)
  | operation (a : Action) (arg : SymbolRegistryScript.Expr)
  deriving Repr, Lean.ToExpr

def evaluate (s : State) : Probe → Option Output
  | .value x => SymbolRegistryScript.eval s x
  | .operation a x => do
    SymbolRegistryScript.resume (← SymbolRegistryScript.eval s x) fun t v => perform t v a

theorem abrupt (bad : SymbolRegistryScript.eval s x = some (.error e,t)) :
    evaluate s (.operation a x) = some (.error e,t) := by rw [evaluate,bad];rfl

theorem direct_sound (ok : perform s x (.inherited m) = some out) (prior : Symbols.Pool) :
    Realized (Symbols.replay prior s.history) x m out := by
  rw [perform] at ok
  split at ok
  · exact invoke_sound s m x ok prior
  · cases ok

theorem string_symbol (s : State) (t : Symbols.Token) :
    perform s (.token t) .stringify = invoke s .toString (.token t) := rfl

theorem string_wrapper (s : State) (t : Symbols.Token) :
    perform s (.wrapped t) .stringify = some (.error .typeError,s) := rfl

inductive Statement where
  | bind (name : String) (x : SymbolRegistryScript.Expr)
  | compare (x y : Probe) (equal : Bool)
  | typeError (x : Probe)
  | prototype (x : SymbolRegistryScript.Expr) (equal : Bool)
  deriving Repr, Lean.ToExpr

abbrev Program := List Statement

def step (s : State) : Statement → Option State
  | .bind name x => SymbolRegistryScript.step s (.bind name x)
  | .compare x y same => do
    let (.ok a,t) ← evaluate s x | none
    let (.ok b,u) ← evaluate t y | none
    SymbolRegistryScript.step u (.compare (.literal a) (.literal b) same)
  | .typeError x => do
    let (.error .typeError,t) ← evaluate s x | none
    return t.count
  | .prototype x same => do
    let (.ok v,t) ← SymbolRegistryScript.eval s x | none
    let some token := brand v | none
    let id ← token.resolve (Symbols.replay [] t.history)
    guard (token.known t.history && decide (prototypeTest id = same))
    return t.count

inductive Steps : Program → State → State → Prop where
  | nil : Steps [] s s
  | cons : step s cmd = some t → Steps rest t u → Steps (cmd :: rest) s u

def run : Program → State → Option State
  | [],s => some s
  | cmd :: rest,s => (step s cmd).bind (run rest)

theorem run_iff : run p s = some t ↔ Steps p s t := by
  constructor
  · induction p generalizing s with
    | nil => intro done;cases done;exact .nil
    | cons _ _ ih =>
      intro done
      obtain ⟨_,first,after⟩ := Objects.Assign.bind_some_iff.mp done
      exact .cons first (ih after)
  · intro ok
    induction ok with
    | nil => rfl
    | cons first _ ih => rw [run,first];exact ih

theorem deterministic (left : Steps p s t) (right : Steps p s u) : t = u :=
  Option.some.inj ((run_iff.mpr left).symm.trans (run_iff.mpr right))

def check (p : Program) :=
  match run p {} with
  | some s => decide (0 < s.assertions) && s.log.all Entry.valid
  | none => false

structure Verified (p : Program) : Prop where
  slot : ∀ s, Objects.Boxing.Executes realm initial .call (.symbol s)
    ⟨.normal wrapperId,withBox s,[.box (.symbol s) (.normal wrapperId)]⟩
  parent : ∀ s, Objects.Lineage.objectGet realm initial (.symbol s) =
    some (.normal (.object protoId),withBox s)
  lookup : ∀ s (m : Member), Objects.Search (withBox s) wrapperId m.key 2 (some ⟨protoId,m.desc⟩)
  getter : ∀ pool s, Objects.Get (getterCall pool) (withBox s) wrapperId Member.description.key
    (.symbol s) 2 (.normal (describe (Symbols.description pool s)),withBox s)
  boxedGetter : ∀ pool s, Objects.Get (getterCall pool) (withBox s) wrapperId Member.description.key
    (.object wrapperId) 2 (.normal (describe (Symbols.description pool s)),withBox s)
  primitive : ∀ pool i hint, Objects.Conversion.Exotic.Converts (conversion pool)
    Symbols.Constant.toPrimitive.id (withBox i) hint (.object wrapperId) (.normal (.symbol i),withBox i)
  applied : ∀ s m x out, invoke s m x = some out → ∀ prior,
    Realized (Symbols.replay prior s.history) x m out
  execution : ∃ s, Steps p {} s ∧ 0 < s.assertions ∧
    ∀ prior, Symbols.Earlier prior → Symbols.Interprets prior s.history ∧
      BigIntMethod.Visits (Entry.Agrees prior) s.log

theorem verified (ok : check p = true) : Verified p := by
  refine ⟨symbol_box,lineage,inherited,getter_primitive,getter_wrapper,primitive_of_wrapper,
    fun s m x _ => invoke_sound s m x,?_⟩
  rw [check] at ok
  cases hit : run p {} with
  | none => rw [hit] at ok;cases ok
  | some t =>
    rw [hit,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨t,run_iff.mp hit,ok.1,fun _ prior =>
      ⟨Symbols.interprets prior _,SymbolRegistryScript.replay_all prior ok.2⟩⟩

end JsProof.Test262.SymbolMethod
