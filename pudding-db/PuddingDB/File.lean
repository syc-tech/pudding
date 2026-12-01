/-! The database's only C code: a file handle that can read and write at any position. -/

namespace PuddingDB

private opaque FileImpl : NonemptyType

/-- An open file. It closes when it is no longer used. -/
def File : Type := FileImpl.type

instance : Nonempty File := FileImpl.property

namespace File

@[extern "pudding_file_open"]
private opaque openRaw (path : @& String) (writable : Bool) : IO File

/-- Open an existing file or directory for reading. With `writable`, open a file for reading and
writing, and create it if it is missing. -/
def «open» (path : System.FilePath) (writable := false) : IO File := openRaw path.toString writable

/-- Read at a byte position. This returns fewer bytes only at the end of the file. -/
@[extern "pudding_file_read"]
opaque read (file : @& File) (offset : UInt64) (size : USize) : IO ByteArray

@[extern "pudding_file_write"]
opaque write (file : @& File) (offset : UInt64) (bytes : @& ByteArray) : IO Unit

@[extern "pudding_file_size"]
opaque size (file : @& File) : IO UInt64

@[extern "pudding_file_truncate"]
opaque truncate (file : @& File) (size : UInt64) : IO Unit

/-- Force a file to disk. For a directory, this makes new and renamed files in it durable. -/
@[extern "pudding_file_sync"]
opaque sync (file : @& File) : IO Unit

/-- Keep earlier writes to a file ahead of later ones on disk. Unlike `sync`, this can return before
they are on disk, so never use it to decide that data is safe. -/
@[extern "pudding_file_barrier"]
opaque barrier (file : @& File) : IO Unit

end File
end PuddingDB
