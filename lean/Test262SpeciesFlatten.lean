import Test262SpeciesOps

/-! ECMA-262 (2025) §§23.1.3.13–14, fixed depth one. The outer loop
may map. The inner walk never invokes the mapper or expands recursively.
Both walks skip holes, stop on an abrupt completion and retain all
earlier writes. Only numeric lengths on object receivers are supported. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpeciesScripts
open Objects

def budget : Nat := 64

def measure (h : Realm) (id : ObjectId) : Option (Outcome State Nat) :=
  (get h id Assign.lengthKey).bind fun seen =>
    Outcome.bind seen fun value t =>
      (base.convert t value).map (Outcome.map ArraySearch.toLength)

abbrev Place := Realm → Nat → Nat → V → Option (Outcome State Nat)

def place (dest : ObjectId) : Place := fun h pos _ x =>
  if pos < ArraySearch.limit then
    (define h dest pos x).map (Outcome.map fun _ => pos+1)
  else some (.typeError,h)

def walk (accept : Place) (src : ObjectId) (h : Realm) (pos i : Nat) :
    Nat → Option (Outcome State Nat)
  | 0 => some (.normal pos,h)
  | n+1 =>
    (ArraySearch.probe base .indexOf h src i).bind fun seen =>
      Outcome.bind seen fun slot t =>
        match slot with
        | none => walk accept src t pos (i+1) n
        | some x =>
          (accept t pos i x).bind fun step =>
            Outcome.bind step fun next u => walk accept src u next (i+1) n

def bounded (accept : Place) (src : ObjectId) (h : Realm) (pos len : Nat) :=
  if len ≤ budget then walk accept src h pos 0 len else none

def expand (dest : ObjectId) : Place := fun h pos i x =>
  match x with
  | .object item =>
    (isArray h item).bind fun test =>
      Outcome.bind test fun array t =>
        if array then
          (measure t item).bind fun len =>
            Outcome.bind len fun n u => bounded (place dest) item u pos n
        else place dest t pos i x
  | _ => place dest h pos i x

def mapper (src dest : ObjectId) : Option V → Place
  | none => expand dest
  | some cb => fun h pos i x =>
    (callback h ⟨cb,.undef,[x,index i,.object src]⟩).bind fun mapped =>
      Outcome.bind mapped fun y t => expand dest t pos i y

def flatten (h : Realm) (id : ObjectId) (cb : Option V) : Option (Outcome State V) :=
  (measure h id).bind fun measured =>
    Outcome.bind measured fun len t =>
      if cb.any (fun f => !callable t f) then some (.typeError,t) else
        (ops.allocate t id 0).bind fun created =>
          Outcome.bind created fun dest u =>
            (bounded (mapper id dest cb) id u 0 len).map (Outcome.map fun _ => Value.object dest)

variable {h t : Realm} {id i n pos dest len : Nat} {accept : Place} {v : V} {cb : Option V}

theorem hole (missing : ArraySearch.probe base .indexOf h id i = some (.normal none,t)) :
    walk accept id h pos i (n+1) = walk accept id t pos (i+1) n := by
  rw [walk,missing]
  rfl

theorem blocked (hit : ArraySearch.probe base .indexOf h id i = some (.normal (some v),t))
    {u : Realm} (fail : accept t pos i v = some (.typeError,u)) :
    walk accept id h pos i (n+1) = some (.typeError,u) := by
  rw [walk,hit]
  dsimp only [Option.bind,Outcome.bind]
  rw [fail]

theorem locked_index (small : pos < ArraySearch.limit)
    (fail : define h dest pos v = some (.typeError,h)) :
    place dest h pos i v = some (.typeError,h) := by
  rw [place,ite_eq_left small,fail]
  rfl

theorem mapped_once (mapped : callback h ⟨v,.undef,[x,index i,.object id]⟩ = some (.normal y,t)) :
    mapper id dest (some v) h pos i x = expand dest t pos i y := by
  rw [mapper]
  dsimp only
  rw [mapped]
  rfl

theorem length_failure (off : resolve h id = some none) :
    flatten h id cb = some (.typeError,h) := by
  rw [flatten,measure,(no_trap off Assign.lengthKey).1]
  rfl

theorem allocated_zero (measured : measure h id = some (.normal len,t))
    (valid : cb.any (fun f => !callable t f) = false)
    {u : Realm} (created : ops.allocate t id 0 = some (.normal dest,u)) :
    flatten h id cb =
      (bounded (mapper id dest cb) id u 0 len).map (Outcome.map fun _ => Value.object dest) := by
  rw [flatten,measured]
  dsimp only [Option.bind,Outcome.bind]
  rw [valid,ite_eq_right Bool.false_ne_true,created]

end JsProof.Test262.SpeciesScripts
