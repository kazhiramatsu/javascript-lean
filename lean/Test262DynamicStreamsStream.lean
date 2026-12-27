import Test262DynamicStreamsPull

/-!
Three requests reach a single generator before any import reaction. The array form emits all three imports in one uninterrupted expression. Each yield form emits its next import only after resolving the preceding request. A rejection completes the pending head with the same reason and closes the generator. The shared request-buffer invariant witnesses exact FIFO delivery.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicStreams
open AsyncGeneratorRequests (Buffer)
open AsyncGeneratorQueue (Response)
open Objects.Assign (bind_some_iff)

structure Timing where
  first : Bool
  second : Bool
  last : Bool
  deriving Repr

structure Schedule where
  loader : Timing
  consumer : Timing
  deriving Repr

def elements : List Source := [.first,.second,.bad]

inductive Phase where
  | suspendedStart | executing | suspendedYield | completed
  deriving Repr, DecidableEq

structure Stream where
  buffer : Buffer := {}
  phase : Phase := .suspendedStart
  sent : List Source := []
  waiting : List Source := []
  closed : Bool := false
  deriving Repr

def initial : Producer → List Source
  | .loop => elements
  | _ => [.first]

-- All requests are submitted before any reaction. Only the first
-- next on a suspended generator enters its body.
def resume (mode : Producer) (sent : List Source) (waiting : List Source) : List Source :=
  match mode,waiting with
  | .loop,_ | _,[] => sent
  | _,next :: _ => sent ++ [next]

def submit (mode : Producer) (s : Stream) (id : Nat) : Option Stream :=
  match s.phase with
  | .suspendedStart =>
    some {s with buffer := s.buffer.push id, phase := .executing, sent := initial mode, waiting := elements}
  | .executing => some {s with buffer := s.buffer.push id}
  | .suspendedYield =>
    some {s with buffer := s.buffer.push id, phase := .executing, sent := resume mode s.sent s.waiting}
  | .completed => some {s with buffer := (s.buffer.push id).close}

def submittedThree (mode : Producer) : Stream :=
  ⟨⟨[0,1,2],[0,1,2],[]⟩,.executing,initial mode,elements,false⟩

theorem submitted_all (mode : Producer) :
    (do
      let s ← submit mode {} 0
      let t ← submit mode s 1
      submit mode t 2) = some (submittedThree mode) ∧
    (submittedThree mode).buffer.Ordered := ⟨rfl,rfl⟩

def settle (mode : Producer) (s : Stream) (id : Nat) (qs : List Nat)
    (rest : List Source) (r : Response) (closed : Bool) : Stream :=
  let q := s.buffer.reply id r qs
  match r with
  | .reject _ => ⟨q.close,.completed,s.sent,[],closed⟩
  | .item .. =>
    ⟨q,if qs.isEmpty then .suspendedYield else .executing,
      if qs.isEmpty then s.sent else resume mode s.sent rest,rest,closed⟩

def step (x : Results) (mode : Producer) (s : Stream) (early : Bool) : Option Stream := do
  let .executing := s.phase | none
  let id :: qs := s.buffer.pending | none
  let src :: rest := s.waiting | none
  let (r,closed) ← produce x mode id early src
  return settle mode s id qs rest r closed

theorem ordered {x mode s early t} (h : step x mode s early = some t)
    (hs : s.buffer.Ordered) : t.buffer.Ordered := by
  unfold step at h
  cases phase : s.phase <;> rw [phase] at h <;> try cases h
  cases requests : s.buffer.pending with
  | nil => rw [requests] at h; cases h
  | cons i is =>
    rw [requests] at h
    cases waiting : s.waiting with
    | nil => rw [waiting] at h; cases h
    | cons src rest =>
      rw [waiting] at h
      obtain ⟨⟨r,closeSync⟩,_,h⟩ := bind_some_iff.mp h
      cases h
      cases r with
      | reject e => exact (hs.reply requests (.reject e)).close
      | item v done => exact hs.reply requests (.item v done)

def firstSent (mode : Producer) : List Source :=
  if mode = .loop then elements else [.first,.second]

def one (x : Results) (mode : Producer) : Stream :=
  ⟨⟨[0,1,2],[1,2],[(0,expected x mode .first)]⟩,.executing,
    firstSent mode,[.second,.bad],false⟩

def two (x : Results) (mode : Producer) : Stream :=
  ⟨⟨[0,1,2],[2],[(0,expected x mode .first),(1,expected x mode .second)]⟩,.executing,
    elements,[.bad],false⟩

def complete (x : Results) (mode : Producer) : Stream :=
  ⟨⟨[0,1,2],[],[(0,expected x mode .first),(1,expected x mode .second),
    (2,.reject x.error)]⟩,.completed,elements,[],decide (mode = .loop)⟩

theorem after_completion (x : Results) (mode : Producer) (id : Nat) :
    ∃ s, submit mode (complete x mode) id = some s ∧ s.sent = elements ∧
      s.buffer.pending = [] ∧ s.buffer.delivered =
        (complete x mode).buffer.delivered ++ [(id,AsyncGeneratorRequests.ended)] :=
  ⟨_,rfl,rfl,rfl,rfl⟩

theorem first {x mode b} :
    step x mode (submittedThree mode) b = some (one x mode) := by
  refine bind_some_iff.mpr ⟨_,produced x mode 0 b .first,?_⟩
  cases mode <;> rfl

theorem second {x mode b} : step x mode (one x mode) b = some (two x mode) := by
  refine bind_some_iff.mpr ⟨_,produced x mode 1 b .second,?_⟩
  cases mode <;> rfl

theorem third {x mode b} : step x mode (two x mode) b = some (complete x mode) := by
  refine bind_some_iff.mpr ⟨_,produced x mode 2 b .bad,?_⟩
  cases mode <;> rfl

def run (x : Results) (mode : Producer) (t : Timing) : Option Stream := do
  let s ← submit mode {} 0
  let s ← submit mode s 1
  let s ← submit mode s 2
  let s ← step x mode s t.first
  let s ← step x mode s t.second
  step x mode s t.last

theorem finished (x : Results) (mode : Producer) (t : Timing) :
    run x mode t = some (complete x mode) ∧ (complete x mode).buffer.Ordered ∧
    (complete x mode).buffer.pending = [] ∧
    (complete x mode).buffer.delivered.map Prod.fst = [0,1,2] := by
  have order := ordered (third (x := x) (mode := mode) (b := t.last))
    (ordered (second (b := t.second))
      (ordered (first (b := t.first)) (submitted_all mode).2))
  refine ⟨?_,order,rfl,order.drained rfl⟩
  change (do
    let s ← step x mode (submittedThree mode) t.first
    let s ← step x mode s t.second
    step x mode s t.last) = _
  exact bind_some_iff.mpr ⟨_,first,bind_some_iff.mpr ⟨_,second,third⟩⟩

end JsProof.Test262.DynamicStreams
