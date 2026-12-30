import Test262ErmLocalScope

/-!
The reentry program captures values and stack. Its only disposer
appends to a genuine dense array and calls the same receiver again.
Application begins by marking the stack disposed. The generic reentry
lemma validates the optimized callback path against the full drain.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmLocal
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame)

open ResourcePromise (Data)
open ResourceEffect (Env)

structure Reentry where
  env : Env
  stack : ObjectId
  receiver : ObjectId
  fn : ObjectId
  item : Nat

def Reentry.entry (c : Reentry) := Resources.Entry.use c.fn c.receiver

def Reentry.invocation (c : Reentry) : Resources.Invocation :=
  ⟨c.fn,.object c.receiver,[]⟩

def Reentry.closed (c : Reentry) (h : World) :=
  Resources.install c.stack .sync .disposed h

def Reentry.pending (c : Reentry) (h : World) :=
  h.extra.stacks c.stack = some (Resources.Kind.sync,Resources.Phase.pending [c.entry])

def prepareEntry (s : Frame) (n : Nat) : Option (Reentry × World) := do
  let i ← ResourceEffect.resolve s "stack" "use"
  guard (ResourceStack.load .sync s.heap 2 "Symbol" = some (.object 19))
  guard (ResourceStack.load .sync s.heap 19 "dispose" = some (.symbol 0))
  let (fn,t) := ResourceStack.makeFunction false s.heap
  let (r,u) := t.allocate (ResourceStack.plain.put (.symbol 0) (.fresh (.object fn)))
  let (.ok (.object out),v) ← Resources.register (ResourceStack.hooks .sync) .sync
    (.object i) (.use (.object r)) u | none
  guard (out = r)
  let actual ← ResourceEffect.resolve {s with heap := v} "stack" "dispose"
  guard (actual = i)
  let c : Reentry := ⟨s.env,i,r,fn,n⟩
  guard (v.extra.stacks i = some (.sync,.pending [c.entry]))
  some (c,v)

def forbidden : Resources.Invoke Data := fun _ _ => none

/-- The inner call cannot invoke any callback after the stack was
    marked disposed. Using a rejecting fallback here would fail if a
    second call escaped the empty-list rule. -/
def nested (c : Reentry) : Resources.Invoke Data := fun request h => do
  guard (request = c.invocation)
  let t ← ResourceEffect.Log.push c.env h "values" (num c.item)
  let i ← ResourceEffect.resolve ⟨c.env,t⟩ "stack" "dispose"
  let (.ok (.ok (.primitive .undef)),u) ←
    Resources.dispose 39 forbidden (.object i) t | none
  some (.ok .undef,u)

theorem reentered {c : Reentry} {h u : World}
    (pending : c.pending h)
    (write : ResourceEffect.Log.push c.env (c.closed h) "values" (num c.item) = some u)
    (same : ResourceEffect.resolve ⟨c.env,u⟩ "stack" "dispose" = some c.stack)
    (closed : u.extra.stacks c.stack = some (.sync,.disposed)) :
    Resources.dispose 39 (nested c) (.object c.stack) h = some (.ok (.ok .undef),u) ∧
    (∀ call, Resources.dispose 39 call (.object c.stack) u = some (.ok (.ok .undef),u)) := by
  have again := Resources.repeat_dispose closed 39
  have once : nested c c.invocation (c.closed h) = some (.ok .undef,u) := by
    unfold nested
    refine Assign.bind_some_iff.mpr ⟨(),ResourceStack.gate.mpr rfl,?_⟩
    refine Assign.bind_some_iff.mpr ⟨_,write,Assign.bind_some_iff.mpr ⟨_,same,?_⟩⟩
    exact Assign.bind_some_iff.mpr ⟨_,again forbidden,rfl⟩
  refine ⟨?_,again⟩
  rw [Resources.sync_started pending]
  have drain : Resources.drain 39 (nested c) [c.entry]
      (.ok .undef : Resources.Pending V) (c.closed h) = some (.ok .undef,u) :=
    Resources.drain_iff.mpr (.normal (call := c.invocation) rfl once .nil)
  change (Resources.drain 39 (nested c) [c.entry]
      (.ok .undef : Resources.Pending V) (c.closed h)).bind _ = _
  rw [drain]
  rfl

def setup := runLocal .sync ["values","stack"] [.variableDef "values" .array,stack .sync]

def reenter (n expected : Nat) (h : World) : Option World := do
  let s ← setup h
  let (c,t) ← prepareEntry s n
  let u ← ResourceEffect.Log.push c.env (c.closed t) "values" (num c.item)
  let i ← ResourceEffect.resolve ⟨c.env,u⟩ "stack" "dispose"
  guard (i = c.stack)
  guard (u.extra.stacks c.stack = some (.sync,.disposed))
  let f ← ResourceEffect.compare ⟨c.env,u⟩ false "values" [.constant (num expected)]
  some f.heap

end JsProof.Test262.ErmLocal
