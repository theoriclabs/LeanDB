import LeanDb.Model

namespace TestsModel.Wave2Prereqs
open LeanDb.Model Ontology

private def check (ok : Bool) (why : String) : IO Unit := do
  unless ok do throw (IO.userError why)

private def roundTrip [Wire A] [BEq A] (value : A) : Bool :=
  let codec := Wire.codec (α := A)
  (codec.decode (codec.encode value)).toOption == some value

private def paging : IO Unit := do
  check (roundTrip OrderDir.asc && roundTrip OrderDir.desc) "order direction wire codec"
  check (roundTrip (SqlParam.integer (-9223372036854775808))) "exact signed SQL integer"
  for sortVal in [none, some (.integer 9223372036854775807), some (.text "é .+%/🎮"), some (.text "")] do
    let cursor : PageCursor := ⟨sortVal, "9223372036854775807"⟩
    let token := cursor.toToken
    check (token.toList.all fun c => c.isAlphanum || c == '.' || c == '-') "URL token alphabet"
    check ((PageCursor.ofToken token).toOption == some cursor) "cursor token round trip"
    check (roundTrip ({ rows := #["kernel"], nextCursor := some cursor, totalCount := some 32 } :
      PageResult String)) "page wire round trip"
  for token in ["v3.2.n", "v1.0.n", "v1.02.n", "v1.2.i.-0", "v1.2.i.9223372036854775808",
      "v1.2.t.c0af", "v1.2.t.00", "v1.2.t.f", "v1.2.t.A1", "v1.2.n.extra",
      "v2.0.n", "v2.2.t.0", "v2.2.t.55296", "v2.2.t.065", "v2.2.t.65-", "v2.2.t.1114112"] do
    check (!(PageCursor.ofToken token).isOk) s!"accepted malformed cursor {token}"

private def fanOut : IO Unit := do
  let broker ← PubSub.new
  let source ← (← broker.listen Invalidation.transportChannel).invalidationsWhere (fun _ => true) (some "public")
  let feed ← InvalidationFeed.ofSubscription source
  try
    let onlyA ← feed.subscribe ["a"]
    let both ← feed.subscribe ["a", "b"]
    let none ← feed.subscribe []
    let emit := fun entity revision scope => broker.publish Invalidation.transportChannel
      (Invalidation.encode { entity, revision, scope := some scope })
    emit "a" 8 "private"
    emit "a" 2 "public"
    emit "a" 1 "public"
    emit "b" 1 "public"
    let next := fun sub => do
      let result ← Subscription.recvTimeout sub 2000
      return result.bind fun notice => (Invalidation.decode notice.payload).toOption
    check ((← next onlyA) == some ⟨"a", 2, some "public"⟩) "filtered feed event"
    check ((← next both) == some ⟨"a", 2, some "public"⟩ &&
      (← next both) == some ⟨"b", 1, some "public"⟩) "independent per-entity watermarks"
    check ((← onlyA.tryRecv).isNone && (← none.tryRecv).isNone) "unrequested invalidation"
    feed.close
    check (← (·.isNone) <$> both.recv) "feed close did not wake downstream"
    let closed ← EIO.toBaseIO (feed.subscribe ["a"])
    check (!closed.isOk) "late listener attached to a closed feed"
  finally
    feed.close

def run : IO Unit := do
  paging
  fanOut
  IO.println "view page codecs and shared invalidation feed passed"

end TestsModel.Wave2Prereqs
