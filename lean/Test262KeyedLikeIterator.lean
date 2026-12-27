import Test262KeyedLikeProtocol

/-!
A keys generator suspends before its first yield. An ordinary keys
function executes immediately. Verify the generator projection against
GeneratorMethod.resume for arbitrary strictness and literal values.
The private array iterator sees a fresh dense array with no mutations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedLike
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open CompoundAccess (plain)
open KeyedTable (Binding)
open KeyedCombine (Call)

inductive Iter where
  | fresh
  | pendingThrow
  | suspended (first : Bool) (todo : List Datum)
  | values (todo : List V)
  | completed

def openKeys (h : World) : Keys → Option Iter
  | .failCall => none
  | .failNext => some .pendingThrow
  | .generator vs => some (.suspended true vs)
  | .values vs => do
    let xs := vs.map Value.primitive
    let (.object i,s) ← KeyedTable.dense {heap := h} xs | none
    KeyedCombine.reads s i xs
    return .values xs

def next : Iter → Option (Option V × Iter)
  | .fresh | .pendingThrow => none
  | .suspended _ [] | .values [] | .completed => some (none,.completed)
  | .suspended _ (v::vs) => some (some (.primitive v),.suspended false vs)
  | .values (v::vs) => some (some v,.values vs)

def close : Iter → Option Iter
  | .values vs => some (.values vs)
  | .suspended _ _ => some .completed
  | _ => none

def hooks (h : World) (arg : Instance) (live : Keyed.Table) : Keyed.Combine.Hooks Iter where
  data _ := live
  has cur k := do return (← hasResult k arg.shape.has,cur)
  keys _ := openKeys h arg.shape.keys
  next := next
  close := close

def code : List Datum → List GeneratorMethod.Op
  | [] => []
  | d::ds => .load (.leaf (.value d)) :: .pause :: .drop :: code ds

def frame (strict first : Bool) (ds : List Datum) : GeneratorMethod.Frame :=
  {code := if first then code ds else .drop::code ds, strict := strict, params := [],
    actual := [], slots := Arguments.visible 0 []}

def suspended (strict first : Bool) (ds : List Datum) : GeneratorMethod.Status :=
  if first then .suspendedStart (frame strict true ds)
  else .suspendedYield (frame strict false ds) []

theorem compile_yields (d : Datum) (ds : List Datum) :
    code (d::ds) =
      (GeneratorMethod.Action.eval (.pause (.single (.leaf (.value d))))).compile ++ code ds := rfl

theorem literal_step (h : GeneratorMethod.Memory) (strict first : Bool)
    (sent : V) (d : Datum) (ds : List Datum) :
    GeneratorMethod.Resumed h sent (suspended strict first (d::ds))
      ⟨h,suspended strict false ds,.normal ⟨.primitive d,false⟩⟩ := by
  cases first <;> exact GeneratorMethod.resume_sound rfl

theorem literal_end (h : GeneratorMethod.Memory) (strict first : Bool) (sent : V) :
    GeneratorMethod.Resumed h sent (suspended strict first [])
      ⟨h,.completed,.normal ⟨.undef,true⟩⟩ := by
  cases first <;> exact GeneratorMethod.resume_sound rfl

theorem generator_next {more : Iter} {ds : List Datum} {v : V} {first : Bool}
    (step : next (.suspended first ds) = some (some v,more)) :
    ∃ tail, more = .suspended false tail ∧
      ∀ h strict sent, GeneratorMethod.Resumed h sent (suspended strict first ds)
        ⟨h,suspended strict false tail,.normal ⟨v,false⟩⟩ := by
  cases ds with
  | nil => cases step
  | cons _ tail =>
    cases step
    exact ⟨tail,rfl,fun h strict sent => literal_step h strict first sent _ tail⟩

theorem array_inputs {h : World} {ds : List Datum} {cur : Iter}
    (ok : openKeys h (.values ds) = some cur) :
    let xs := ds.map Value.primitive
    ∃ i s, KeyedTable.dense {heap := h} xs = some (.object i,s) ∧
      KeyedCombine.Reads s i xs ∧ cur = .values xs := by
  obtain ⟨⟨v,_⟩,made,ok⟩ := unpack ok
  cases v <;> try contradiction
  obtain ⟨_,read,done⟩ := unpack ok
  cases done;exact ⟨_,_,made,KeyedCombine.reads_iff.mp read,rfl⟩

theorem left_throws (h : World) :
    openKeys h .failCall = none ∧ openKeys h .failNext = some .pendingThrow ∧
      next .pendingThrow = none := ⟨rfl,rfl,rfl⟩

theorem called {arg : Instance} {k : V} {xs : Keyed.Table} {h : World}
    {cur last : Iter} {b : Bool}
    (ok : (hooks h arg xs).has cur k = some (b,last)) :
    Returns k arg.shape.has b ∧ last = cur := by
  obtain ⟨_,res,done⟩ := unpack ok
  cases done;exact ⟨has_iff.mp res,rfl⟩
end JsProof.Test262.KeyedLike
