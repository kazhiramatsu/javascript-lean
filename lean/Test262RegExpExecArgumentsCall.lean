import ObjectArguments
import Test262RegExpExecReuseRun

/-! An ordinary zero-formal function captures its arguments object,
increments a reset counter and returns a held value. With no formal
parameters, the non-strict map is empty. The visible length and index
descriptors therefore agree in both Script modes. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpExecArguments
open Objects
open Values (Text)
open RegExpActions
open StringScripts (World State getter)

structure Slots where
  args : String
  count : String
  deriving Lean.ToExpr

structure Closure where
  slots : Slots
  held : Objects.Value

def reset (h : World) (b : Slots) : World :=
  {h with extra := {h.extra with ticks := [], locals :=
    [⟨b.args,.undef,false⟩,⟨b.count,.primitive (.number .posZero),true⟩]}}

def actual (s : Text) := Arguments.visible 0 [.primitive (.text s)]

theorem visible (s : Text) :
    (actual s).own Assign.lengthKey = some (Arguments.size 1) ∧
    (actual s).own RegExpExec.zeroKey = some (.fresh (.primitive (.text s))) :=
  ⟨Arguments.initial_length _ _,Arguments.initial_index 0 [.primitive (.text s)] 0
    (show 1 ≤ Arrays.maxLength by decide) (by decide)⟩

def capture (h : World) (b : Slots) (s : Text) : World :=
  let (i,t) := h.allocate (actual s)
  {t with extra.locals := ⟨b.args,.object i,false⟩ :: t.extra.locals}

def callback : Callback Closure := fun c h _ s => do
  let t ← StringScripts.bump (some c.slots.count) (capture h c.slots s)
  return (.normal c.held,t)

theorem called {c : Closure} (ran : callback c h i s = some out) :
    ∃ t, out = (.normal c.held,t) ∧
      t.extra.ticks = c.slots.count :: h.extra.ticks ∧
      t.nodes = (h.allocate (actual s)).2.nodes := by
  obtain ⟨t,bump,rest⟩ := Assign.bind_some_iff.mp ran
  cases rest
  obtain ⟨ticks,heap⟩ := StringScripts.incremented bump
  exact ⟨t,rfl,ticks,heap⟩

theorem fresh_arguments (h : World) (b : Slots) (s : Text) :
    let i := (h.allocate (actual s)).1
    h.node i = none ∧ (capture h b s).node i = some (actual s) :=
  ⟨h.allocate_fresh _,h.node_allocate _⟩

def argument (h : World) : Option Text → Option (Objects.Value × World)
  | none => some (.primitive .null,h)
  | some text => StringScripts.simple (.array (some (.text text))) h

theorem own_element (h : World) (text : Text)
    (ok : argument h (some text) = some (v,t)) :
    ∃ j o, v = .object j ∧ h.node j = none ∧ t.node j = some o ∧
      o.own RegExpExec.zeroKey = some (.fresh (.primitive (.text text))) := by
  change some (_,_) = some (v,t) at ok
  cases ok
  let array := Arrays.build (some 1) 1 [some (.primitive (.text text))]
  exact ⟨_,array,rfl,h.allocate_fresh array,h.node_allocate array,rfl⟩

end JsProof.Test262.RegExpExecArguments
