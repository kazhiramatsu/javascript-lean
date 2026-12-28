import Test262DateValueSequence

/-!
The first call receives the object after all prefix arguments. The
observations after that call include the counter and arguments length.
Subsequent writes preserve the count through to the last heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateValue
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open DateStatic (Ready)
open DateTable (Table)
open DateHook (Clean Hook)
open DateRealm (Holds)
open DateSetter (Computed New)
open TemporalLex (lexAll Tokens)
open GeneratorMeta (unpack guarded)

def evaluate (p : Program) : Option Epoch := do
  let start ← p.start.eval
  let q := p.first
  guard (q.count == 1 && q.length == 0)
  let op ← firstEdit q.method start q.leading q.answer
  let v := op.slot start
  guard (q.expected.check op.result v)
  run v p.rest

def check (p : Program) := (evaluate p).isSome

def Executed (p : Program) (r : Table) (utc : ObjectId) (w : World Nat) : Prop :=
  let q := p.first
  ∃ i e a j f b c out slot d t last,
    New r utc w p.start i e a ∧
    DateBrand.Prepared r.realm a true [.object j] b ∧
    Initial r b i j f q.method q.leading q.answer out c ∧
    c.heap.extra = q.count ∧
    IntrinsicOwn.Reads c.heap b.heap.nodes.length Assign.lengthKey (ArrayCallback.indexValue q.length) ∧
    Computed r utc c q.expected out slot d ∧ Holds r.realm d i slot ∧
    Sequence r utc i d p.rest t last ∧ Holds r.realm t i last ∧ t.heap.extra = q.count

def Verified (p : Program) :=
  ∀ r utc w, Ready r utc w → Clean r w → w.heap.extra = 0 → Executed p r utc w

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  have someResult : ∃ v, evaluate p = some v := by
    cases h : evaluate p with
    | some v => exact ⟨v,rfl⟩
    | none => rw [check,h] at ok; cases ok
  obtain ⟨v,ok⟩ := someResult
  rw [evaluate] at ok
  obtain ⟨e,beginning,ok⟩ := unpack ok
  obtain ⟨_,tests,ok⟩ := unpack ok
  obtain ⟨op,write,ok⟩ := unpack ok
  obtain ⟨_,expected,tail⟩ := unpack ok
  obtain ⟨count,len⟩ := Bool.and_eq_true_iff.mp (guarded tests)
  intro r utc w pre clean zero
  obtain ⟨i,a,fresh,ra⟩ := DateSetter.fresh pre beginning
  have ext := fresh.allocate.extendsOld
  obtain ⟨j,f,b,prepared,hook,keep,_,obj⟩ := DateHook.prepare ra.table
    (clean.keep ext) fresh.allocate.holds
  obtain ⟨c,call,rc,updated⟩ := initial (ra.preserved keep) obj hook write
  obtain ⟨d,goal,extend⟩ := DateSetter.computed rc (guarded expected)
  have held := DateSetter.keep updated extend
  obtain ⟨t,path,last,same⟩ := sequence (rc.preserved extend) held tail
  have counter : c.heap.extra = p.first.count := by
    rw [call.count,keep.1,ext.1,zero,Nat.eq_of_beq_eq_true count]
  refine ⟨i,e,a,j,f,b,c,_,_,d,t,v,fresh,prepared,call,counter,?_,goal,held,
    path,last,same.trans (extend.1.trans counter)⟩
  rw [Nat.eq_of_beq_eq_true len]
  exact call.length

theorem realized {p : Program} (h : Verified p) :
    ∃ r utc w, Ready r utc w ∧ Clean r w ∧ w.heap.extra = 0 ∧ Executed p r utc w := by
  have pre := DateStatic.Example.ready 0
  have clean : Clean DateStatic.Example.table (DateStatic.Example.world 0) := ⟨{},rfl,rfl,rfl⟩
  exact ⟨_,_,_,pre,clean,rfl,h _ _ _ pre clean rfl⟩

def Pass (strict : Bool) (source : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict source ts ∧ parse ts = some p ∧ Verified p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok⟩

end JsProof.Test262.DateValue
