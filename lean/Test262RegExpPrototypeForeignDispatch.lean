import Test262RegExpPrototypeForeignGetter

/-! The direct getter dispatch is indexed by the callee identity.
The generic flags and toString accessors use ordinary [[Get]] on
the unchanged receiver, so they pick that receiver's own intrinsics. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpPrototypeForeign
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open PrimitiveHome (key)
open RegExpFlags (Flag)
open RegExpDisplay (Render)
open IntrinsicOwn (Reads)

def fields : List Field := .source :: RegExpFlags.order.map Field.flag

def methods (r : Side) := fields.map (fun f => (f.getter r,(r,f)))

def lookup (i : ObjectId) :=
  (methods .home ++ methods .guest).lookup i

theorem recovered (r : Side) (f : Field) : lookup (f.getter r) = some (r,f) := by
  cases f with
  | source => cases r <;> rfl
  | flag f => cases r <;> cases f <;> rfl

def direct (render : Render) : Calls State := fun g v _ h =>
  match lookup g with
  | some (r,f) => (applyGetter render r v f,h)
  | none => (.typeError,h)

theorem invocation (h : World) (render : Render) (r : Side) (f : Field) (v : Objects.Value) :
    direct render (f.getter r) v [] h = (applyGetter render r v f,h) := by
  rw [direct,recovered]

theorem different (h : World) (render : Render) (f : Field) :
    direct render (f.getter .home) Side.guest.rx [] h = (.typeError,h) := by
  rw [invocation,cross]

variable {h : World}

theorem localRead (root : Rooted h) (render : Render) (r : Side) (f : Field) :
    Get (direct render) h r.proto f.key r.rx 1 (.normal f.defaultResult,h) := by
  refine ⟨_,.own (root (prototype r).1) (role r f).1,read_iff.mpr ?_⟩
  change direct render (f.getter r) r.rx [] h = _
  rw [invocation,own]

theorem collected (root : Rooted h) (render : Render) (r : Side) (fs : List Flag) :
    RegExpFlags.collect (direct render) r.proto 1 fs h = some (.normal [],h) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have hit := get_iff.mp (localRead root render r (.flag f))
    change get _ _ _ f.key (.object r.proto) _ = some (.normal .undef,h) at hit
    rw [RegExpFlags.collect,hit]
    dsimp only [Bind.bind,Option.bind,Outcome.bind]
    rw [ih]
    rfl

theorem gathered (root : Rooted h) (render : Render) (r : Side) :
    RegExpFlags.run (direct render) 1 h r.rx = some (.normal (.primitive (.text [])),h) := by
  rw [Side.rx,RegExpFlags.run,collected root render r]
  rfl

theorem aggregate (root : Rooted h) (render : Render) (r : Side) :
    RegExpFlags.Executed (direct render) 1 h r.rx (.normal (.primitive (.text [])),h) :=
  RegExpFlags.run_iff.mp (gathered root render r)

def callbacks (render : Render) : Calls State := fun i v args h =>
  if i = Side.home.atId 7 ∨ i = Side.guest.atId 7 then
    (RegExpFlags.run (direct render) 1 h v).getD (.typeError,h)
  else direct render i v args h

theorem flagsRead (root : Rooted h) (render : Render) (r : Side) :
    Get (callbacks render) h r.proto Strings.Protocol.flags r.rx 1
      (.normal (.primitive (.text [])),h) := by
  have hit : (surface r).own Strings.Protocol.flags =
      some (RegExpDisplay.descriptor (r.atId 7)) := by cases r <;> rfl
  have yes : r.atId 7 = Side.home.atId 7 ∨ r.atId 7 = Side.guest.atId 7 := by
    cases r <;> exact (by first | exact Or.inl rfl | exact Or.inr rfl)
  refine ⟨_,.own (root (prototype r).1) hit,read_iff.mpr ?_⟩
  change callbacks render (r.atId 7) r.rx [] h = _
  rw [callbacks,ite_eq_left yes,gathered root render r]
  rfl

theorem sourceRead (root : Rooted h) (render : Render) (r : Side) :
    Get (callbacks render) h r.proto RegExpConstructor.sourceKey r.rx 1
      (.normal (.primitive (.text RegExpDisplay.empty)),h) := by
  refine ⟨_,.own (root (prototype r).1) (role r .source).1,read_iff.mpr ?_⟩
  have no : ¬ (Field.source.getter r = Side.home.atId 7 ∨
      Field.source.getter r = Side.guest.atId 7) := by cases r <;> decide
  change callbacks render (Field.source.getter r) r.rx [] h = _
  rw [callbacks,ite_eq_right no,invocation,own]
  rfl

def unitOps (render : Render) : RegExpUnit.Ops State :=
  ⟨StringScripts.operations,callbacks render,StringScripts.getter,1,0⟩

def rendered : Text := RegExpToString.combine RegExpDisplay.empty []

theorem display (root : Rooted h) (render : Render) (r : Side) :
    RegExpToString.Executed (unitOps render) h r.rx (.normal rendered,h) := by
  apply RegExpToString.run_iff.mp
  have a := get_iff.mp (sourceRead root render r)
  have b := get_iff.mp (flagsRead root render r)
  change get (callbacks render) h r.proto RegExpConstructor.sourceKey (.object r.proto) _ = _ at a
  change get (callbacks render) h r.proto Strings.Protocol.flags (.object r.proto) _ = _ at b
  rw [Side.rx,RegExpToString.run]
  unfold RegExpToString.read
  dsimp only [unitOps]
  rw [a]
  change Outcome.after (Outcome.after (get (callbacks render) h r.proto Strings.Protocol.flags
    (.object r.proto) 1) (fun v t => Strings.toText StringScripts.operations t v))
      (RegExpToString.finish RegExpDisplay.empty) = _
  rw [b]
  rfl

end JsProof.Test262.RegExpPrototypeForeign
