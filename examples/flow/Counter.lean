import FlowInput

namespace UserProof
open JsProof.Flow
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

abbrev m := FlowInput.program
def increment : List Stmt := [.ret (.update true false (.ident "n"))]
def counter (j : Nat) (r : Val) : Closure :=
  ⟨[],increment,some [],r,[[⟨"n",.shared j,true⟩]],.lexical⟩

/-- The closure owns a fixed location. It can coexist with other counters. -/
structure Ready (h : Heap) (id j : Nat) (n : Int) : Prop where
  fresh : Module.callableAt m id = none
  saved : ∃ r, closureAt h id = some (counter j r)
  valid : j < h.extra.cells.length
  value : Module.entryAt h.extra.cells j = some (some (big n))

def tick (id j : Nat) : Contract where
  name := ""
  pre := fun h _ _ => ∃ n, Ready h id j n
  post := fun h _ _ out t => ∀ n, Ready h id j n →
    out = .ok (big (n+1)) ∧ t = Env.replaceCell h j (big (n+1)) ∧ Ready t id j (n+1)

theorem Ready.after {h id j n} (ok : Ready h id j n) (v : Int) :
    Ready (Env.replaceCell h j (big v)) id j v := by
  refine ⟨ok.fresh,ok.saved,?_,Env.replaced ok.valid _⟩
  simpa only [Env.replaceCell,List.length_set] using ok.valid

theorem tick_ok (cs : Contracts) (id j : Nat) : CallableMeets m cs id (tick id j) := by
  apply CallableMeets.closure
  rintro h _ args ⟨n,ok⟩
  obtain ⟨r,found⟩ := ok.saved
  let s := (counter j r).start args h
  have read : Runs (guarded m cs) (Act.localValue m "n") s (.ok (big n)) s := by
    have now : Module.reference m s "n" = some (some (big n)) := ok.value
    rw [Act.localValue,Runs.read_iff,now]
    exact .done
  have write := Runs.write_shared (s := s) (sys := guarded m cs) (name := "n")
    (x := "n") (i := j) rfl ok.valid ok.value (big (n+1))
  refine ⟨ok.fresh,_,found,.ok (big (n+1)),_,Runs.returned
    (Runs.updateBig (b := true) (keep := false) (lhs := .ident "n")
      (raw := .localVar "n") .done .done (n := n) read write),?_⟩
  intro k other
  have same := Option.some.inj (ok.value.symm.trans other.value)
  cases same
  exact ⟨rfl,rfl,ok.after _⟩

/-- Use a returned function with any sequence of receivers and argument lists.
A thrown result is retained in the list, so the proof must exclude it. -/
def uses (id : Nat) : List (Val × List Val) → Plan World Request Reply (List Reply)
  | [] => .done []
  | (r,args)::more => .request (.invoke id r args) fun out =>
      (uses id more).bind fun rest => .done (out::rest)

def expected (n : Int) : Nat → List Reply
  | 0 => []
  | k+1 => .ok (big (n+1)) :: expected (n+1) k

theorem repeat_ok {id j n cs} {s : World} (ready : Ready s.heap id j n)
    (calls : List (Val × List Val)) :
    wp (guarded m cs) (uses id calls) (fun outputs t =>
      outputs = expected n calls.length ∧ Ready t.heap id j (n + calls.length) ∧
      t.frames = s.frames ∧ t.receiver = s.receiver) s := by
  induction calls generalizing s n with
  | nil =>
    exact wp.done.mpr ⟨rfl,by simpa only [List.length_nil,Int.natCast_zero,Int.add_zero] using ready,rfl,rfl⟩
  | cons call calls ih =>
    obtain ⟨r,args⟩ := call
    rw [uses]
    refine wp.next (tick_ok cs id j s r args ⟨n,ready⟩) ?_
    rintro out u ⟨post,frames,receiver⟩
    obtain ⟨rfl,_,now⟩ := post n ready
    apply wp.bind_iff.mpr
    apply (ih now).consequence
    rintro _ t ⟨rfl,after,ft,rt⟩
    refine wp.done.mpr ⟨rfl,?_,ft.trans frames,rt.trans receiver⟩
    rw [List.length_cons,Int.natCast_succ,Int.add_comm _ 1,← Int.add_assoc]
    exact after

def makeCounter : Contract where
  name := "makeCounter"
  pre := fun h _ args => Module.arrayProto m < h.nodes.length ∧
    ∃ n rest, args = big n :: rest
  post := fun h _ args out t =>
    let id := h.nodes.length
    let j := h.extra.cells.length
    out = .ok (.object id) ∧
    (∀ n rest, args = big n :: rest → Ready t id j n) ∧
    (∀ cs, CallableMeets m cs id (tick id j)) ∧
    ∀ cs (s : World) n calls, Ready s.heap id j n →
      wp (guarded m cs) (uses id calls) (fun outputs u =>
        outputs = expected n calls.length ∧ Ready u.heap id j (n + calls.length) ∧
        u.frames = s.frames ∧ u.receiver = s.receiver) s

def contracts := [makeCounter]
def factory : Decl := ⟨"makeCounter",["n"],true,[.ret (.arrow [] increment (some []))]⟩

theorem factory_ok : Satisfies m contracts factory makeCounter := by
  refine ⟨rfl,?_,?_⟩
  · apply Contract.witness (args := [big 0])
    · intro v mem
      cases List.mem_singleton.mp mem
      exact trivial
    · exact ⟨(Extension.initial m).after_intrinsics,0,[],rfl⟩
  · rintro h r _ ⟨large,n,rest,rfl⟩
    let s : World := ⟨h,[Env.params ["n"] (big n :: rest)],r⟩
    refine ⟨_,_,Runs.returned (Runs.arrow (s := s) m [] increment (some [])),
      rfl,?_,(fun cs => tick_ok cs _ _),fun _ _ _ _ ready => repeat_ok ready _⟩
    intro k xs eq
    cases (List.cons.inj eq).1
    refine ⟨Module.past_builtins (Nat.le_of_lt large),
      ⟨r,Closure.saved s [] increment (some [])⟩,?_,Env.newest _ _⟩
    change h.extra.cells.length < (h.extra.cells ++ [some (big n)]).length
    rw [List.length_append]
    exact Nat.lt_succ_self _

theorem checked : Verified m contracts :=
  ⟨(by intro h; cases h),(by decide +kernel),.cons factory_ok .nil⟩

def client (n : Int) (calls : List (Val × List Val)) : Plan World Request Reply (List Reply) :=
  .request (.invoke 1 .undef [big n]) fun
    | .ok (.object id) => uses id calls
    | _ => .blocked "factory failed"

theorem client_ok (s : World) (large : Module.arrayProto m < s.heap.nodes.length)
    (n : Int) (calls : List (Val × List Val)) :
    wp (guarded m contracts) (client n calls) (fun outputs t =>
      outputs = expected n calls.length ∧
      Ready t.heap s.heap.nodes.length s.heap.extra.cells.length (n + calls.length) ∧
      t.frames = s.frames ∧ t.receiver = s.receiver) s := by
  refine wp.next (factory_ok.invoke (s := s) (id := 1) (r := .undef) (args := [big n])
    rfl rfl ⟨large,n,[],rfl⟩) ?_
  rintro _ u ⟨⟨rfl,ready,_,again⟩,frames,receiver⟩
  apply (again contracts u n calls (ready n [] rfl)).consequence
  rintro outs t ⟨outputs,after,ft,rt⟩
  exact ⟨outputs,after,ft.trans frames,rt.trans receiver⟩

end UserProof
