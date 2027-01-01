import FlowInput

open JsProof.Flow JsProof.Flow.Mapping
namespace UserProof
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
abbrev m := FlowInput.program

def quotient : Contract where
  name := "quotient"
  pre := fun _ _ args => ∃ x rest, args = big x :: rest ∧ x ≠ 0
  post := fun h _ args out t => t = h ∧
    ∀ x rest, args = big x :: rest → out = .ok (big ((120 : Int).tdiv x))

def safe (xs : Items) (n : Nat) :=
  ∀ k v, k < n → xs k = some v → ∃ x, v = big x ∧ x ≠ 0

def answers (xs : Items) : Items := fun k =>
  (xs k).map fun
    | .primitive (.big x) => big ((120 : Int).tdiv x)
    | _ => .undef

def ratios : Contract where
  name := "ratios"
  pre := fun h _ args => ∃ i n xs, args = [.object i] ∧ Source m h i n xs ∧ safe xs n
  post := fun h _ args out t => out = .ok (.object h.nodes.length) ∧
    ∀ i n xs, args = [.object i] → Source m h i n xs → safe xs n →
      Output m h t n (answers xs)

def contracts := [quotient,ratios]
def divide : Decl := ⟨"quotient",["x"],false,[.ret (.binary .div (.lit (big 120)) (.ident "x"))]⟩
def mapExpr := Expr.call (.get (.ident "xs") (key "map")) [.ident "quotient"]
def entry : Decl := ⟨"ratios",["xs"],true,[.ret mapExpr]⟩

theorem division : Satisfies m contracts divide quotient := by
  refine ⟨rfl,?_,?_⟩
  · refine Contract.witness (args := [big 1]) ?_ ⟨1,[],rfl,by decide⟩
    intro x mem; cases List.mem_singleton.mp mem; trivial
  · rintro h r _ ⟨x,rest,rfl,nz⟩
    let s : World := ⟨h,[Env.params ["x"] (big x :: rest)],r⟩
    refine ⟨.ok (big ((120 : Int).tdiv x)),s,Runs.returned ?_,rfl,?_⟩
    · exact Runs.binary (x := big 120) (y := big x) (u := s)
        .done rfl (.localValue rfl) (div_big _ _ nz)
    · intro y extra same
      cases (List.cons.inj same).1
      rfl

theorem callback {xs : Items} {n : Nat} (i : Nat) (ok : safe xs n) :
    Pointwise (guarded m contracts) i 1 n xs (answers xs) := by
  constructor
  · intro k _ missing
    rw [answers,missing]; rfl
  · intro k v lt seen
    obtain ⟨x,rfl,nz⟩ := ok k v lt seen
    refine ⟨big ((120 : Int).tdiv x),by rw [answers,seen]; rfl,?_⟩
    intro s
    obtain ⟨result,t,ran,⟨heap,out⟩,frames,self⟩ :=
      division.invoke (id := 1) (s := s) (r := .undef) (args := [big x,num k,.object i])
        rfl rfl ⟨x,_,rfl,nz⟩
    have same : t = s := by cases t; cases s; cases heap; cases frames; cases self; rfl
    rw [same,out x _ rfl] at ran
    exact ran

theorem accepted {xs : List (Option Val)} (small : xs.length ≤ JsProof.Objects.Arrays.maxLength)
    (valid : InputArray.Allowed (InputArray.base m) xs)
    (ok : safe (JsProof.Objects.Arrays.slot xs) xs.length) :
    admissible m (InputArray.heap m xs) .undef [.object (InputArray.address m)] ∧
    ratios.pre (InputArray.heap m xs) .undef [.object (InputArray.address m)] := by
  refine ⟨⟨.inr (InputArray.valid small valid),trivial,?_⟩,
    _,_,_,rfl,InputArray.source m small,ok⟩
  intro x mem
  cases List.mem_singleton.mp mem
  exact ⟨_,InputArray.allocated m xs⟩

def sample := [some (big 2),none,some (big (-3))]

theorem live : ratios.live m := by
  refine ⟨InputArray.heap m sample,_,_,accepted (xs := sample) (by decide) ?_ ?_⟩
  · intro v mem
    cases mem with
    | head => trivial
    | tail _ rest =>
      cases rest with
      | tail _ tail => cases List.mem_singleton.mp tail; trivial
  · intro k v bound found
    match k with
    | 0 => cases found; exact ⟨2,rfl,by decide⟩
    | 1 => cases found
    | 2 => cases found; exact ⟨-3,rfl,by decide⟩
    | k+3 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 k) bound)

def start (h : Heap) (r : Val) (i : Nat) : World := ⟨h,[Env.params ["xs"] [.object i]],r⟩

theorem map_run {h i n xs} (r : Val) (src : Source m h i n xs) (ok : safe xs n) :
    ∃ t, Runs (guarded m contracts) (eval m mapExpr) (start h r i)
      (.ok (.object h.nodes.length)) {start h r i with heap := t} ∧
      Output m h t n (answers xs) :=
  (callback i ok).expression (s := start h r i) src rfl (.localValue rfl) (.localValue rfl)

theorem checked : Verified m contracts := by
  refine ⟨(by intro bad; cases bad),(by decide +kernel),.cons division
    (.cons (fn := entry) ⟨rfl,live,?_⟩ .nil)⟩
  rintro h r _ ⟨i,n,xs,rfl,src,ok⟩
  obtain ⟨t,ran,_⟩ := map_run r src ok
  refine ⟨_,_,Runs.returned ran,rfl,?_⟩
  intro j count slots same source valid
  cases same
  obtain ⟨u,other,precise⟩ := map_run r source valid
  have equal := congrArg World.heap (ran.deterministic other).2
  change t = u at equal
  cases equal
  exact precise

def badHeap := InputArray.heap m [some (big 0)]
def input := InputArray.address m
def first := Request.invoke 1 .undef [big 0,num 0,.object input]
def badCall : Plan World Request Reply Reply := .send (.invoke 2 .undef [.object input])
def state : World := ⟨badHeap,[],.undef⟩

theorem reaches_zero : ∃ t, Visits (expand m) badCall state first t := by
  refine ⟨?t, ?visit⟩
  case visit =>
    repeat' first | exact Visits.here | apply Visits.inside | apply Visits.read | apply Visits.write

theorem refuses_zero {out t} : ¬ Runs (guarded m contracts) badCall state out t := by
  intro ran
  obtain ⟨s,reached⟩ := reaches_zero
  have allowed : permit m contracts first s := ran.authorized _ _ reached
  obtain ⟨x,rest,args,nz⟩ :=
    (permit_iff (fn := divide) (c := quotient) rfl rfl rfl).mp allowed
  cases args
  exact nz rfl

theorem actual_zero : Runs (system m) badCall state (.error .rangeError)
    { state with heap := ArrayStore.fresh m badHeap 1 } := by
  exact run_sound (m := system m) (n := 48) (by kernel_rfl)

end UserProof
