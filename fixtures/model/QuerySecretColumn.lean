import LeanDb.Model

open LeanDb.Model

structure Credentials where
  hash : PasswordHash
  deriving Entity

-- The hash is stored and has a generated path, but is outside portable queries.
def filterSecret (hash : PasswordHash) : Query Nat :=
  Query.queryCount (T := Credentials) [.on Credentials.hashPath (.eq hash)]

def orderBySecret : Query (PageResult (Row Credentials)) :=
  Query.queryPage [] (.byColumn Credentials.hashPath .asc) 10

def distinctSecrets : Query (Array PasswordHash) :=
  Query.queryDistinct (.of Credentials.hashPath) []
