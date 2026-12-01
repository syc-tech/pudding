import PuddingDB.Deriving

namespace PuddingDB

deriving instance Encode, Decode for Bool
deriving instance Encode, Decode for Option
deriving instance Encode, Decode for Prod
deriving instance Encode, Decode for Sum

end PuddingDB
