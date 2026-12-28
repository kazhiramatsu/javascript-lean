import Test262RegExpNamed
import ObjectRegExpReplace

/-! Zero-formal ordinary exec. Capture its receiver and the actual
arguments object, then increment a mutable counter and return null.
Only the length and index zero are observable, so strict and sloppy
arguments have the same visible properties here. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpInvocation
open Objects
open Values (Text)
open StringScripts (World State)
open RegExpClosures (write localVar increment Reply)
open RegExpExecArguments (actual)
open StringCast (Registry)
open StringMatchIterator (builtinExec)

structure Names where
  count : String
  self : String
  args : String
  deriving Lean.ToExpr

def init (h : World) (n : Names) :=
  write (write (write h n.count (.primitive (.number .posZero))) n.self .undef) n.args .undef

def bindings (n : Names) (h : World) (self : Objects.Value) (s : Text) :=
  let (i,t) := h.allocate (actual s)
  write (write t n.self self) n.args (.object i)

def execute (n : Names) (h : World) (self : Objects.Value) (s : Text) : Option Reply := do
  let t ← increment (bindings n h self s) n.count
  return (.normal (.primitive .null),t)

structure Captured (n : Names) (h : World) (self : Objects.Value) (s : Text) (out : Reply) :
    Prop where
  args : ∃ i t, h.allocate (actual s) = (i,t) ∧ h.node i = none ∧
    (bindings n h self s).node i = some (actual s) ∧
    localVar (bindings n h self s) n.args = some (.object i) ∧
    (actual s).own Assign.lengthKey = some (Arguments.size 1) ∧
    (actual s).own RegExpExec.zeroKey = some (.fresh (.primitive (.text s)))
  receiver : n.args ≠ n.self → localVar (bindings n h self s) n.self = some self
  next : ∃ t k, out = (.normal (.primitive .null),t) ∧
    increment (bindings n h self s) n.count = some t ∧
    localVar t n.count = some (.primitive (.number (.ofNat (k+1)))) ∧
    t.nodes = (bindings n h self s).nodes

theorem captured (ok : execute n h self s = some out) : Captured n h self s out := by
  obtain ⟨t,hit,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  obtain ⟨k,_,_,count,nodes⟩ := RegExpClosures.incremented hit
  refine ⟨⟨_,_,rfl,h.allocate_fresh (actual s),h.node_allocate (actual s),
    RegExpClosures.read_back _ _ _,RegExpExecArguments.visible s⟩,?_,⟨t,k,rfl,hit,count,nodes⟩⟩
  intro ne
  exact (RegExpClosures.frame _ _ _ _ ne).trans (RegExpClosures.read_back _ _ _)

structure Context where
  id : ObjectId
  fn : ObjectId
  names : Names
  literal : RegExpSyntax.Literal
  methods : Registry

def call (c : Context) (h : World) (fn self : Objects.Value)
    (args : List Objects.Value) : Option Reply :=
  if fn = .object c.fn then
    match args with
    | [.primitive (.text s)] => execute c.names h self s
    | _ => none
  else StringCast.call c.methods h fn self args

def native (c : Context) : RegExpUnit.Ops State :=
  {RegExpSteps.ops with
    getter := StringFlags.getter {slots := [(c.id,c.literal.flags)]}
    strings.conversion.callable := fun h v =>
      decide (v = .object c.fn) || StringCast.callable c.methods h v
    strings.conversion.call := call c}

def ops (c : Context) : Objects.RegExpMatches.Ops State where
  exec := RegExpCore.dispatch (native c) (fun i => if i = c.id then some c.literal.code else none)
    builtinExec
  flagsGetter := StringFlags.accessor
  arrayPrototype := RegExpSteps.ops.arrayPrototype
  budget := fun s => s.length + 3

theorem custom {c : Context} (different : c.fn ≠ builtinExec)
    (ok : RegExpExec.call (ops c).exec i s (.object c.fn) h = some out) :
    Captured c.names h (.object i) s out := by
  have ne : Objects.Value.object c.fn ≠ .object builtinExec :=
    fun eq => different (Objects.Value.object.inj eq)
  change RegExpCore.invoke (native c) _ builtinExec h (.object c.fn)
    (.object i) [.primitive (.text s)] = some out at ok
  rw [RegExpCore.invoke,ite_eq_right ne] at ok
  change call c h (.object c.fn) (.object i) [.primitive (.text s)] = some out at ok
  unfold call at ok
  rw [ite_eq_left rfl] at ok
  exact captured ok

end JsProof.Test262.RegExpInvocation
