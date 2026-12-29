import Test262JSONContainerHeap

/-! Data parsing may run after a script mutates prototype properties.
If the initial heaps have the same size, the parser appends exactly
the same nodes, using the same object identities, to either heap.
No inherited property is consulted by JSON object construction. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONAmbient
open Objects
open Objects.Assign (bind_some_iff)
open ModuleJSON.Data (Shape Input ReadValue entries container read initial trim)
open GeneratorMeta (V Store)

def Together (live h t : Store) : Prop :=
  ∃ suffix, h.nodes = initial.nodes ++ suffix ∧ t.nodes = live.nodes ++ suffix

variable {live h t : Store}

theorem Together.length (same : live.nodes.length = initial.nodes.length)
    (pair : Together live h t) : h.nodes.length = t.nodes.length := by
  obtain ⟨suffix,x,y⟩ := pair
  rw [x,y,List.length_append,List.length_append,same]

theorem Together.next (pair : Together live h t) (o : Object) :
    Together live (h.allocate o).2 (t.allocate o).2 := by
  obtain ⟨suffix,x,y⟩ := pair
  refine ⟨suffix ++ [o],?_,?_⟩
  · change h.nodes ++ [o] = _
    rw [x,List.append_assoc]
  · change t.nodes ++ [o] = _
    rw [y,List.append_assoc]

def Tracks (live : Store) (run : ReadValue) : Prop :=
  ∀ {h t xs v out tail}, Together live h t → run h xs = some (v,out,tail) →
    ∃ after, run t xs = some (v,after,tail) ∧ Together live out after

theorem entries_same (same : live.nodes.length = initial.nodes.length)
    {kind n o run} (inside : Tracks live run) (fuel : Nat) :
    Tracks live (entries kind run fuel n o) := by
  induction fuel generalizing n o with
  | zero => intro h t xs v out tail _ impossible; cases impossible
  | succ fuel ih =>
    intro h t xs v out tail pair ok
    rw [entries] at ok ⊢
    obtain ⟨⟨k,keyRest⟩,label,ok⟩ := bind_some_iff.mp ok
    obtain ⟨⟨x,s,bodyRest⟩,value,ok⟩ := bind_some_iff.mp ok
    obtain ⟨next,step,related⟩ := inside pair value
    rw [label]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [step]
    dsimp only at ok
    dsimp only [Option.bind_eq_bind,Option.bind]
    cases clean : trim bodyRest with
    | nil => rw [clean] at ok; cases ok
    | cons c rest =>
      rw [clean] at ok
      dsimp only at ok ⊢
      cases closed : c == kind.close with
      | true =>
        rw [closed] at ok
        cases ok
        refine ⟨_,?_,related.next _⟩
        rw [related.length same]
        rfl
      | false =>
        rw [closed] at ok
        obtain ⟨u,valid,more⟩ := bind_some_iff.mp ok
        obtain ⟨after,done,aligned⟩ := ih related more
        exact ⟨after,bind_some_iff.mpr ⟨u,valid,done⟩,aligned⟩

theorem container_same (same : live.nodes.length = initial.nodes.length)
    {run} (inside : Tracks live run) (kind : Shape) :
    Tracks live (container kind run) := by
  intro h t xs v out tail pair ok
  rw [container] at ok ⊢
  cases clean : trim xs with
  | nil => rw [clean] at ok; cases ok
  | cons c rest =>
    rw [clean] at ok
    dsimp only at ok ⊢
    cases closed : c == kind.close with
    | true =>
      rw [closed] at ok
      cases ok
      refine ⟨_,?_,pair.next _⟩
      rw [pair.length same]
      rfl
    | false =>
      rw [closed] at ok
      exact entries_same (run:=run) (kind:=kind) (n:=0) (o:=kind.base) same inside xs.length pair ok

theorem read_same (same : live.nodes.length = initial.nodes.length) (fuel : Nat) : Tracks live (read fuel) := by
  induction fuel with
  | zero => intro h t xs v out tail _ impossible; cases impossible
  | succ fuel ih =>
    intro h t xs v out tail pair ok
    rw [ModuleJSON.Data.read] at ok ⊢
    -- Decide each literal prefix constructively. The generic splitter
    -- for the wildcard branch of this lexer uses classical choice.
    generalize leading : trim xs = head at ok ⊢
    by_cases obj : head = '{' :: head.tail
    · rw [obj] at ok ⊢; exact container_same (run:=read fuel) same ih .record pair ok
    by_cases arr : head = '[' :: head.tail
    · rw [arr] at ok ⊢; exact container_same (run:=read fuel) same ih .array pair ok
    by_cases str : head = '"' :: head.tail
    · rw [str] at ok ⊢
      obtain ⟨⟨_,_⟩,hit,eq⟩ := bind_some_iff.mp ok
      cases eq; exact ⟨t,bind_some_iff.mpr ⟨_,hit,rfl⟩,pair⟩
    by_cases nil : head = 'n'::'u'::'l'::'l'::head.drop 4
    · rw [nil] at ok ⊢; cases ok; exact ⟨t,rfl,pair⟩
    by_cases no : head = 'f'::'a'::'l'::'s'::'e'::head.drop 5
    · rw [no] at ok ⊢; cases ok; exact ⟨t,rfl,pair⟩
    by_cases yes : head = 't'::'r'::'u'::'e'::head.drop 4
    · rw [yes] at ok ⊢; cases ok; exact ⟨t,rfl,pair⟩
    rw [ModuleJSON.Data.read.match_3.eq_7 _ head _ _ _ _ _ _ _
      (fun _ h => obj (by rw [h]; rfl)) (fun _ h => arr (by rw [h]; rfl))
      (fun _ h => str (by rw [h]; rfl)) (fun _ h => nil (by rw [h]; rfl))
      (fun _ h => no (by rw [h]; rfl)) (fun _ h => yes (by rw [h]; rfl))] at ok ⊢
    obtain ⟨⟨_,_⟩,hit,eq⟩ := bind_some_iff.mp ok
    cases eq; exact ⟨t,bind_some_iff.mpr ⟨_,hit,rfl⟩,pair⟩

def substitute (live h : Store) : Store := ⟨live.nodes ++ h.nodes.drop 2,()⟩

theorem substitute_eq {out : Store} (pair : Together live h out) :
    substitute live h = out := by
  obtain ⟨suffix,x,y⟩ := pair
  cases out with
  | mk nodes extra =>
    cases extra
    change nodes = _ at y
    rw [substitute,x,y]
    rfl

def Actual (live : Store) (xs : Values.Text) (v : V) (out : Store) : Prop :=
  ∃ source rest, GeneratorMeta.ascii source = xs ∧
    read (source.utf8ByteSize+1) live (bytes source) = some (v,out,rest) ∧ trim rest = []

theorem actual (same : live.nodes.length = initial.nodes.length) {xs v}
    (ok : JSONGrammar.Constructed xs v h) : Actual live xs v (substitute live h) := by
  obtain ⟨source,rest,eq,run,done⟩ := ok
  have seed : Together live initial live := ⟨[],rfl,(List.append_nil _).symm⟩
  obtain ⟨out,step,matchHeap⟩ := read_same same _ seed run
  rw [substitute_eq matchHeap]
  exact ⟨source,rest,eq,step,done⟩

end JsProof.Test262.JSONAmbient
