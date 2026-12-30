import ObjectRegExpMatches
import ObjectRegExpQueryResult

/-! ECMA-262 (2025) §22.2.6.8. Specialize the result read while
keeping the existing exec, append, AdvanceStringIndex, abrupt and
post-test rules. The ordinary specialization agrees definitionally. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpMatchLens
open RegExpExec (Ops Request zeroKey)
open RegExpMatches (Cursor classify Action Answer commit Committed commit_iff allocate)
open RegExpQueryResult (Reader)
open Outcome (after Follows)

variable {S : Type} {ops : Ops S} {q : Request} {h : Heap S}
  {array proto : ObjectId} {x y : Cursor S} {r : Reader S}

def ordinary (ops : Ops S) : Reader S where
  get h i := RegExpExec.get ops h i zeroKey
  Read h i := RegExpExec.Read ops h i zeroKey
  exactRead := RegExpExec.read_iff

def proxies (hooks : Proxies.Hooks S) (getter : Calls S) : Reader S where
  get h i := Proxies.get hooks getter h i zeroKey (.object i)
  Read h i out := Proxies.get hooks getter h i zeroKey (.object i) = some out
  exactRead := Iff.rfl

def inspect (r : Reader S) (ops : Ops S) (q : Request) (array n : Nat) :
    Option ObjectId → Heap S → Option (Answer S)
  | none,h => some (.normal none,h)
  | some i,h =>
    after (r.get h i) fun v t =>
      after (Strings.toText ops.strings t v) (commit ops q array n i)

def Inspected (r : Reader S) (ops : Ops S) (q : Request) (array n : Nat) :
    Option ObjectId → Heap S → Answer S → Prop
  | none,h,out => (Completion.normal none,h) = out
  | some i,h,out =>
    Follows (r.Read h i) (fun v t =>
      Follows (Strings.Coerced ops.strings t v .string ops.strings.codec.asText)
        (Committed ops q array n i)) out

theorem inspect_iff :
    inspect r ops q array n result h = some out ↔ Inspected r ops q array n result h out := by
  cases result with
  | none => exact ⟨Option.some.inj,congrArg some⟩
  | some =>
    exact Outcome.after_iff (fun _ => r.exactRead) fun _ _ =>
      Outcome.after_iff (fun _ => Strings.coerce_iff) fun _ _ => commit_iff

def next (r : Reader S) (ops : Ops S) (q : Request) (array n : Nat) (h : Heap S) :=
  after (RegExpExec.run ops h q.receiver q.subject) (inspect r ops q array n)

def Next (r : Reader S) (ops : Ops S) (q : Request) (array n : Nat) (h : Heap S) :=
  Follows (RegExpExec.Executes ops h q.receiver q.subject) (Inspected r ops q array n)

theorem next_iff : next r ops q array n h = some out ↔ Next r ops q array n h out :=
  Outcome.after_iff (fun _ => RegExpExec.run_iff) fun _ _ => inspect_iff

def step (r : Reader S) (ops : Ops S) (q : Request) (array : Nat) (x : Cursor S) := do
  let ans ← next r ops q array x.count x.heap
  return classify array x.count ans

def Step (r : Reader S) (ops : Ops S) (q : Request) (array : Nat) (x : Cursor S) (k : Action)
    (y : Cursor S) :=
  ∃ ans, Next r ops q array x.count x.heap ans ∧ classify array x.count ans = (k,y)

theorem step_iff : step r ops q array x = some (k,y) ↔ Step r ops q array x k y := by
  constructor
  · intro hit
    obtain ⟨ans,got,done⟩ := Assign.bind_some_iff.mp hit
    exact ⟨ans,next_iff.mp got,Option.some.inj done⟩
  · rintro ⟨ans,got,eq⟩
    rw [step,next_iff.mpr got]
    exact congrArg some eq

theorem count (yes : Step r ops q array x .again y) : y.count = x.count+1 := by
  obtain ⟨⟨k,t⟩,_,eq⟩ := yes
  cases k with
  | typeError | throwValue => cases eq
  | normal answer =>
    cases answer with
    | none => cases eq
    | some => cases eq;rfl

theorem exhausted (miss : RegExpExec.Executes ops h q.receiver q.subject (.normal none,t)) :
    Step r ops q array ⟨h,n⟩ (.exit (.normal (if n = 0 then .primitive .null else .object array)))
      ⟨t,n⟩ :=
  ⟨_,.normal miss rfl,rfl⟩

theorem ran_iff : PostTest.run (step r ops q array) fuel x = some (c,y) ↔
    PostTest.Within (Step r ops q array) fuel x c y :=
  PostTest.within_iff step_iff

def collect (r : Reader S) (ops : Ops S) (q : Request) (proto fuel : Nat) (h : Heap S) :
    Option (Outcome S Value) := do
  let (a,t) := allocate proto h
  let (c,y) ← PostTest.run (step r ops q a) fuel ⟨t,0⟩
  return (c,y.heap)

def Collected (r : Reader S) (ops : Ops S) (q : Request) (proto fuel : Nat) (h : Heap S)
    (out : Outcome S Value) :=
  let (a,t) := allocate proto h
  ∃ c y, PostTest.Within (Step r ops q a) fuel ⟨t,0⟩ c y ∧ (c,y.heap) = out

theorem collect_iff :
    collect r ops q proto fuel h = some out ↔ Collected r ops q proto fuel h out := by
  unfold collect Collected
  cases u : allocate proto h
  constructor
  · intro hit
    obtain ⟨⟨c,y⟩,ran,done⟩ := Assign.bind_some_iff.mp hit
    exact ⟨c,y,ran_iff.mp ran,Option.some.inj done⟩
  · rintro ⟨c,y,ran,eq⟩
    dsimp only
    rw [ran_iff.mpr ran]
    exact congrArg some eq

theorem ordinary_eq (ops : Ops S) (q : Request) (proto fuel : Nat) (h : Heap S) :
    collect (ordinary ops) ops q proto fuel h = RegExpMatches.collect ops q proto fuel h := rfl

end JsProof.Objects.RegExpMatchLens
