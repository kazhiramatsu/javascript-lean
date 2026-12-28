import Test262SuppressionBasic
import ObjectArraySearch

/-! Observe the message-conversion write before inspecting the fresh error. GetOwnPropertyNames uses the actual key order and each indexOf call uses the shared array search with the previous call's final heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Suppression
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourceStack (Family load Reads load_iff plain native fixed makeFunction callable marker gate)
open ResourcePromise (World)

structure Order where
  result : Values.Text
  flagValue : Bool
  first : Values.Text
  second : Values.Text
  third : Values.Text
  deriving Repr, Lean.ToExpr

def names (o : Object) := o.ownKeys.filterMap fun k => match k with
  | .string s => some (Objects.Value.primitive (.text s))
  | .symbol _ => none

def nameArray (h : World) (i : ObjectId) : Option (ObjectId × Nat × World) := do
  expect h 2 "Object" (.object 15)
  expect h 15 "getOwnPropertyNames" (.object 43)
  let o ← h.node i
  let vs := names o
  let a ← Arrays.literal (some 31) (vs.map some)
  let (id,u) := h.allocate a
  return (id,vs.length,u)

def search (n : Nat) := ArraySearch.ordinary calls (fun _ _ => none)
    (fun h v => if v = num n then some (.normal (.natural n),h) else none)

def query (id : ObjectId) (s : Values.Text) : ArraySearch.Request :=
  ⟨.indexOf,.object id,.primitive (.text s),none⟩

def foundAt (h : World) (id : ObjectId) (n : Nat) (s : Values.Text) :
    Option (Nat × World) := do
  expect h id "indexOf" (.object 47)
  let trail ← ArraySearch.run (search n) h (query id s) n
  let .normal (some k) := trail.result | none
  guard (k < n)
  return (k,trail.heap)

theorem searched {h id n s k t} (ok : foundAt h id n s = some (k,t)) :
    Reads .sync h id "indexOf" (.object 47) ∧ k < n ∧
    ∃ tr, ArraySearch.Searches (search n) h (query id s) tr ∧ tr.keys.length ≤ n ∧
      tr.result = .normal (some k) ∧ tr.heap = t := by
  obtain ⟨⟨⟩,get,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨tr,run,last⟩ := Assign.bind_some_iff.mp rest
  have ⟨trace,fuel⟩ := ArraySearch.run_iff.mp run
  cases eq : tr.result with
  | normal item =>
    cases item with
    | none => rw [eq] at last; cases last
    | some j =>
      rw [eq] at last
      obtain ⟨⟨⟩,lt,r⟩ := Assign.bind_some_iff.mp last
      cases r
      exact ⟨expected get,gate.mp lt,_,trace,fuel,eq,rfl⟩
  | _ => rw [eq] at last; cases last

def indices (p : Order) (h : World) (i : ObjectId) : Option World := do
  let (id,n,t) ← nameArray h i
  let (a,t) ← foundAt t id n p.first
  let (b,t) ← foundAt t id n p.second
  guard (b = a + 1)
  let (c,t) ← foundAt t id n p.third
  guard (c = b + 1)
  return t

/-- The comparisons test adjacency, even when the host supplies
additional keys ahead of the message. No index is assumed to be zero. -/
theorem adjacent {p h i u} (ok : indices p h i = some u) :
    ∃ id n s t z a, nameArray h i = some (id,n,s) ∧
      foundAt s id n p.first = some (a,t) ∧
      foundAt t id n p.second = some (a+1,z) ∧
      foundAt z id n p.third = some (a+1+1,u) := by
  obtain ⟨⟨id,n,s⟩,list,r⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨a,t⟩,one,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨⟨b,z⟩,two,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨⟨⟩,ab,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨⟨c,v⟩,three,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨⟨⟩,bc,last⟩ := Assign.bind_some_iff.mp r
  cases last
  cases gate.mp ab
  cases gate.mp bc
  exact ⟨_,_,_,_,_,_,list,one,two,three⟩

def startOrder (h : World) (p : Order) : Option (Suppressed.Args × Prepared × World) := do
  let h := h.setNode 45 (({} : Object).put cell (.fresh (flag false)))
  let m ← prepare h (.record [(.string,.observe p.result)])
  let (e,t) := m.heap.allocate plain
  let (s,t) := t.allocate plain
  return (⟨.object e,.object s,m.value⟩,m,t)

def order (h : World) (p : Order) : Option World := do
  let (a,m,t) ← startOrder h p
  let (i,v) ← create (ordinary t m.call) (some 38) a t
  expect v 45 "messageStringified" (flag p.flagValue)
  indices p v i

theorem ordered {h p u} (ok : order h p = some u) :
    ∃ a m t i v, startOrder h p = some (a,m,t) ∧
      Suppressed.Constructed (ordinary t m.call) (some 38) a t (.normal i,v) ∧
      Reads .sync v 45 "messageStringified" (flag p.flagValue) ∧ indices p v i = some u := by
  obtain ⟨⟨a,m,t⟩,start,r⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨i,v⟩,made,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨⟨⟩,flagRead,last⟩ := Assign.bind_some_iff.mp r
  exact ⟨_,_,_,_,_,start,(created made).2,expected flagRead,last⟩

end JsProof.Test262.Suppression
