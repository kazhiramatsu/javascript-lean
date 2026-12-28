import Test262AnnexPropertyHeap

/-!
Declaration setup for a new global and two existing writable data properties. The ordinary global variable alias and both generated branch names are disjoint. The first helper sees any existing value and its unchanged attributes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexProperty
open AnnexEval (V State Form Literal)
open AnnexOverwrite (Flags realm globalId)
open GeneratorMeta (key str repack unpack)

inductive Initial where
  | fresh | fixed | hidden
  deriving Lean.ToExpr

def Initial.flags : Initial → Flags
  | .fresh => ⟨true,true⟩
  | .fixed => ⟨true,false⟩
  | .hidden => ⟨false,true⟩

def Initial.prior : Initial → Bool
  | .fresh => false
  | _ => true

def Initial.value : Initial → V
  | .fresh => .undef
  | _ => str "x"

def start (k : Initial) :=
  if k.prior then AnnexOverwrite.define realm k.flags k.value else some realm

def first (k : Initial) :=
  if k.prior then AnnexOverwrite.put realm k.flags k.value else realm

theorem started (k) : start k = some (first k) := by
  cases k <;> rfl

/-- The first pass handles legacy aliases in declaration order.
The explicit VarDeclaredName global is different from both aliases.
Its initializer runs only after all bindings exist. -/
def prepare (k : Initial) (form : Form) : Option State := do
  let s ← start k
  let u ← AnnexEval.bindings .absent .global true form.declarations s
  let a ← LexicalDynamic.declare u.globals (key "global") true
  let b ← LexicalDynamic.put a (key "global") self
  pure {u with globals := b}

def additional (form : Form) : Option Objects.Descriptor :=
  if AnnexConflict.alternate form then some (.fresh .undef) else none

structure Prepared (k : Initial) (form : Form) (s : State) : Prop where
  steps : ∃ u a b, start k = some (first k) ∧
    AnnexEval.Aliases .absent .global true form.declarations (first k) u ∧
    LexicalDynamic.declare u.globals (key "global") true = some a ∧
    LexicalDynamic.put a (key "global") self = some b ∧ s = {u with globals := b}
  reference : bound s
  before : s.globals.own (key "f") = some (k.flags.data k.value)
  other : s.globals.own (key "_f") = additional form
  freshHeap : s.functions = realm.functions

theorem prelude {k form s} (ok : prepare k form = some s) :
    ∃ u a b, start k = some (first k) ∧
      AnnexEval.Aliases .absent .global true form.declarations (first k) u ∧
      LexicalDynamic.declare u.globals (key "global") true = some a ∧
      LexicalDynamic.put a (key "global") self = some b ∧ s = {u with globals := b} := by
  unfold prepare at ok
  rw [started] at ok
  obtain ⟨_,eq,ok⟩ := unpack ok
  cases eq
  obtain ⟨_,legacy,ok⟩ := unpack ok
  obtain ⟨_,decl,ok⟩ := unpack ok
  obtain ⟨_,aliasSet,ok⟩ := unpack ok
  cases ok
  exact ⟨_,_,_,started _,AnnexEval.bindings_iff.mp legacy,decl,aliasSet,rfl⟩

theorem prepared (k form) : ∃ s, prepare k form = some s ∧ Prepared k form s := by
  suffices facts : ∃ s, prepare k form = some s ∧ bound s ∧
      s.globals.own (key "f") = some (k.flags.data k.value) ∧
      s.globals.own (key "_f") = additional form ∧ s.functions = realm.functions by
    obtain ⟨_,ok,a,b,c,d⟩ := facts
    exact ⟨_,ok,prelude ok,a,b,c,d⟩
  cases k <;> cases form <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩

theorem prepare_iff {k form s} : prepare k form = some s ↔ Prepared k form s := by
  constructor
  · intro ok
    obtain ⟨_,run,ready⟩ := prepared k form
    cases Option.some.inj (run.symm.trans ok)
    exact ready
  · intro ready
    obtain ⟨_,_,_,init,a,b,c,rfl⟩ := ready.steps
    exact repack init (repack (AnnexEval.bindings_iff.mpr a) (repack b (repack c rfl)))

end JsProof.Test262.AnnexProperty
