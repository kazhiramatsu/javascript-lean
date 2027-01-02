import JModelArraySortView
import FlowLinearPaired
import Test262ArraySortResize

/-!
Reuse seed, resize and check instructions. Only sort uses the borrowed
ordinary scheduling rules. The budget is measured in the current heap,
including after a shrink and a later growth. Both views of the buffer
are available at any chosen command boundary.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.SortViews
open Test262
open Flow.Linear (Code machine insist isolate)
open Flow (Runs)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Image owner)
open IteratorResizeCallback (cells)
open IteratorResizeEdit (Memory memory Packet pack unpackCells)
open TypedSortResize (Command Context)
open ArraySortBorrow (ops request)
open ArraySortResize (callback keys)
open TypedResizeComposition (snapshot snapshot_iff)
open DataViewFlow (Trace)
variable {e : Element} {le derived : Bool} {s t : Buffer} {r : Region} {b d : Block}
  {how : TypedSortResize.Order} {c : Context} {u w : Packet} {a : Command} {cmds : List Command}

def borrowed (c : Context) (r : Region) (e : Element) (how : TypedSortResize.Order) :
    Code Memory Unit :=
  let sort := ops r (format e).big (callback how) (keys how)
  insist (how.enabled c) <| .read fun h =>
    (Flow.SortSchedule.invoke (ArrayMethods.range sort.range) sort (request (callback how))
      (cells r h.extra)).bind fun
    | .normal (.object i) => if i = owner then .done () else .blocked "unexpected sort target"
    | _ => .blocked "borrowed sort did not return the receiver"

theorem borrowed_runs (ok : Invocation c r s e le b how t d) :
    Runs machine (borrowed c r e how) (memory s) () (memory t) := by
  have ran := (SortPhases.threshold ok.phases (cap:=cells r s)
    (result:=(.normal (.object owner),memory t))).mpr ⟨rfl,Nat.le_refl _⟩
  unfold borrowed insist
  rw [ok.enabled,ite_eq_left rfl]
  exact .read (Runs.bind_iff.mpr ⟨.normal (.object owner),memory t,Flow.VM.execution_iff.mp ran,
    .done⟩)

def instruction (c : Context) (e : Element) (derived : Bool) : Command → Code Memory Unit
  | .sort x how false => borrowed c (c.setup.views.get x) e how
  | .sort _ _ true => .blocked "no TypedArray validation for borrowed Array sort"
  | a => TypedSortResizeComposition.instruction c e derived a

def Action (c : Context) (s : Buffer) (e : Element) (le : Bool) (b : Block)
    (t : Buffer) (d : Block) : Command → Prop
  | .sort x how false => Invocation c (c.setup.views.get x) s e le b how t d
  | .sort _ _ true => False
  | a => TypedSortResizeComposition.Action c s e le b t d a

theorem action_iff :
    Action c s e le b t d a ↔ ArraySortResize.Runs c s e le b t d a := by
  cases a with
  | sort x how caught =>
    cases caught
    · exact invocation_iff
    · exact Iff.rfl
  | seed => exact TypedSortResizeComposition.action_iff (c:=c) (a:=.seed)
  | resize n => exact TypedSortResizeComposition.action_iff (c:=c) (a:=.resize n)
  | check xs => exact TypedSortResizeComposition.action_iff (c:=c) (a:=.check xs)

theorem executes (derived : Bool) (image : Image e le s b) (ok : Action c s e le b t d a) :
    Runs machine (instruction c e derived a) (memory s) () (memory t) := by
  cases a with
  | sort x how caught =>
    cases caught
    · exact borrowed_runs (c:=c) (how:=how) (r:=c.setup.views.get x) (b:=b) (d:=d) (le:=le) ok
    · exact False.elim ok
  | seed => exact TypedSortResizeComposition.executes (c:=c) (a:=.seed) (d:=d) derived image ok
  | resize n => exact TypedSortResizeComposition.executes (c:=c) (a:=.resize n) (d:=d) derived image ok
  | check xs => exact TypedSortResizeComposition.executes (c:=c) (a:=.check xs) (d:=d) derived image ok

def tick (c : Context) (e : Element) (derived : Bool) (a : Command) : Code Packet Unit :=
  .read fun packet =>
    (isolate (memory (unpackCells packet)) (instruction c e derived a)).bind fun result =>
      .write (pack result.2.extra) (.done ())

def Moved (c : Context) (e : Element) (le : Bool) (u : Packet) (b : Block) (a : Command)
    (w : Packet) (d : Block) :=
  (∃ raw, Action c (unpackCells u) e le b raw d a ∧ w = pack raw) ∧
    Trace (snapshot e le (unpackCells w) d) () () ()

theorem moved_iff : Moved c e le u b a w d ↔ ArraySortResize.Transition c e le u a b w d := by
  rw [Moved,snapshot_iff]
  exact ⟨fun ⟨⟨t,ran,out⟩,valid⟩ => ⟨⟨t,action_iff.mp ran,out⟩,valid⟩,
    fun ⟨⟨t,ran,out⟩,valid⟩ => ⟨⟨t,action_iff.mpr ran,out⟩,valid⟩⟩

theorem tick_runs (derived : Bool) (image : Image e le (unpackCells u) b)
    (ok : Moved c e le u b a w d) : Runs machine (tick c e derived a) u () w := by
  obtain ⟨⟨_,one,rfl⟩,_⟩ := ok
  exact .read (Runs.bind_iff.mpr ⟨_,_,Flow.Linear.isolate_iff.mpr
    ⟨executes derived image one,rfl⟩,.write .done⟩)

def program (c : Context) (e : Element) (le derived : Bool) :
    Flow.Linear.Paired.Program Packet Block Command where
  valid packet block := Trace (snapshot e le (unpackCells packet) block) () () ()
  step := Moved c e le
  code := tick c e derived
  projects ok moved := tick_runs derived (snapshot_iff.mp ok) moved

def Route (c : Context) (e : Element) (le derived : Bool) (u : Packet) (b : Block)
    (cmds : List Command) (w : Packet) (d : Block) :=
  Flow.Linear.Paired.Path (program c e le derived) u b cmds w d

theorem route_iff (image : Image e le (unpackCells u) b) :
    (∃ w d, Route c e le derived u b cmds w d) ↔ ArraySortResize.Steps c e le u b cmds := by
  induction cmds generalizing u b with
  | nil => exact ⟨fun _ => .done image,fun _ => ⟨u,b,snapshot_iff.mpr image,rfl,rfl⟩⟩
  | cons a rest ih =>
    constructor
    · rintro ⟨_,_,_,mid,q,one,tail⟩
      have first := moved_iff.mp one
      exact .more first ((ih first.stored).mp ⟨_,_,tail⟩)
    · intro run
      cases run with
      | more first rest =>
        obtain ⟨last,final,ran⟩ := (ih first.stored).mpr rest
        exact ⟨last,final,snapshot_iff.mpr image,_,_,moved_iff.mpr first,ran⟩

theorem trace (ok : Route c e le derived u b cmds w d) :
    Trace (Flow.Series.compile (tick c e derived) cmds) u () w :=
  Flow.Linear.Paired.trace ok

theorem split {left right : List Command} :
    Route c e le derived u b (left ++ right) w d ↔
      ∃ mid q, Route c e le derived u b left mid q ∧ Route c e le derived mid q right w d :=
  Flow.Linear.Paired.append

theorem unique {other : Packet} {b' d' : Block} {le' : Bool}
    (first : Route c e le derived u b cmds w d)
    (second : Route c e le' derived u b' cmds other d') : w = other := by
  have once := Flow.Linear.trace_iff.mp (trace first)
  have twice := Flow.Linear.trace_iff.mp (trace second)
  exact (Prod.mk.inj (Option.some.inj (once.symm.trans twice))).2

end JsProof.JSCert.Registered.SortViews
