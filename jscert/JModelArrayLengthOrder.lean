import JModelArrayLengthCallback

/-!
Both public surfaces start in the state left by the prior example.
After allocating the fresh target, the first surfaces report TypeError
and the second surfaces report false. All reads refer to that round's
final state. Each round can be replayed independently from its cut.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.LengthOrder
open Test262 Test262.ArraySizeOrder
open ArrayLengthVM
open Objects.Assign (lengthKey indexKey)
variable {m : Method} {h t z : Memory} {obs : Observation} {e : ArraySizeOrder.Example}
  {p : ArraySizeOrder.Program} {helper : Bool}

def Checked (h : Memory) : Observation → Prop
  | .calls _ expected => h.extra.count = expected
  | .hints xs => ∀ call,
      Read call h h.extra.log lengthKey (.object h.extra.log) h.nodes.length
        (.normal (.primitive (.number (.ofNat xs.length))),h) ∧
      ∀ j x tail, xs.drop j = x :: tail →
        Read call h h.extra.log (indexKey j) (.object h.extra.log) h.nodes.length
          (.normal (.primitive (.text x)),h)

theorem checked_iff : Checked h obs ↔ obs.Valid h := by
  cases obs with
  | calls => exact Iff.rfl
  | hints =>
    exact forall_congr' fun _ => and_congr read_iff <|
      forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
        forall_congr' fun _ => read_iff

def Created (e : ArraySizeOrder.Example) (h t : Memory) :=
  reset e h = some t ∧ t.extra.receiver = h.nodes.length ∧ h.node t.extra.receiver = none ∧
    ∃ o, Objects.Arrays.literal (some proto) (slots e.items) = some o ∧
      t.node t.extra.receiver = some o ∧ ∀ i prior, h.node i = some prior → t.node i = some prior

def Round (m : Method) (h : Memory) (task : Bool × ArraySizeOrder.Example) (z : Memory) :=
  ∃ t, Created task.2 h t ∧ Attempted m t z ∧
    Run (invoke (methods m) t.extra.receiver (m.request task.1)) t (expected task.1,z) ∧
    task.2.check.check z = true ∧ Checked z task.2.check

theorem round_iff {first : Bool} : Round m h (first,e) z ↔ PassedOne m e h z := by
  constructor
  · rintro ⟨t,created,invoked,_,guard',seen⟩
    have ran := attempted_iff.mp invoked
    exact ⟨⟨t,created.1,ran,refused ran⟩,guard',checked_iff.mp seen⟩
  · rintro ⟨⟨t,reset',ran,_⟩,guard',seen⟩
    have attempted := attempted_iff.mpr ran
    exact ⟨t,⟨reset',reset_fresh reset'⟩,attempted,surfaces attempted first,guard',checked_iff.mpr seen⟩

def RoundTrip (p : ArraySizeOrder.Program) (z : Memory) :=
  Series.Path (Round p.code) (initial p.code) [(true,p.first),(false,p.second)] z

theorem round_trip_iff : RoundTrip p z ↔ Complete p z := by
  rw [RoundTrip,Series.cons,Complete]
  exact exists_congr fun _ => and_congr round_iff (Series.one.trans round_iff)

theorem endpoints (ok : RoundTrip p z) :
    ∃ h u t, Created p.first (initial p.code) h ∧ Attempted p.code h u ∧
      Run (invoke (methods p.code) h.extra.receiver (p.code.request true)) h (.typeError,u) ∧
      Checked u p.first.check ∧ Created p.second u t ∧ Attempted p.code t z ∧
      Run (invoke (methods p.code) t.extra.receiver (p.code.request false)) t
        (.normal (.primitive (.flag false)),z) ∧ Checked z p.second.check := by
  obtain ⟨u,⟨h,left,a,raised,_,before⟩,more⟩ := Series.cons.mp ok
  obtain ⟨t,right,b,reported,_,last⟩ := Series.one.mp more
  exact ⟨h,u,t,left,a,raised,before,right,b,reported,last⟩

def Observed (helper : Bool) (p : ArraySizeOrder.Program) :=
  p.code.helper = helper ∧ ∃ z, RoundTrip p z ∧ ∀ t, RoundTrip p t → t = z

theorem observed_iff : Observed helper p ↔ Passed helper p := by
  refine and_congr_right fun _ => ?_
  constructor
  · exact fun ⟨z,path,_⟩ => ⟨z,round_trip_iff.mp path⟩
  · exact fun ⟨z,ran⟩ => ⟨z,round_trip_iff.mpr ran,
      fun _ other => (round_trip_iff.mp other).unique ran⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {world : W}
    {helper mode : Bool} {src : String} :
    Pass helper mode src ↔ Accepted sys world lexAll parse mode src (Observed helper) :=
  Series.file fun _ => observed_iff.symm

end JsProof.JSCert.Registered.LengthOrder
